import Mathlib
import Conjectures.Bsd.ClosureShaStarEuclidGoalV1
import Conjectures.Bsd.ShaStarEuclideanOfFlatsV1.B01SoftView

noncomputable section

namespace Conjectures.Bsd.ShaStarEuclideanOfFlatsV1

open Conjectures.Bsd.ShaAvInitialBaseV1
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

-- === ColumnBound & QPrice ===

def ColumnBound {K : Type} [Field K] (v : AbsoluteValue K ℝ) (na : Bool)
    {Y : Type} [Fintype Y] (c : ℝ) (f : Y → K) : Prop :=
  if na then ∀ y, v (f y) ≤ c else ∑ y, v (f y) ≤ c

namespace ColumnBound

variable {K Y : Type} [Field K] {v : AbsoluteValue K ℝ} {na : Bool}
  [Fintype Y] {c d : ℝ} {f : Y → K}

@[simp] lemma true_iff : ColumnBound v true c f ↔ ∀ y, v (f y) ≤ c := Iff.rfl
@[simp] lemma false_iff : ColumnBound v false c f ↔ ∑ y, v (f y) ≤ c := Iff.rfl

lemma of_sum (h : ∑ y, v (f y) ≤ c) : ColumnBound v na c f := by
  cases na with
  | false => exact false_iff.mpr h
  | true =>
    exact true_iff.mpr fun y =>
      (Finset.single_le_sum (f := fun y => v (f y))
        (fun _ _ => v.nonneg _) (Finset.mem_univ y)).trans h

lemma of_single (hc : 0 ≤ c) (h : ∀ y, v (f y) ≤ c)
    (hu : ∀ y z, f y ≠ 0 → f z ≠ 0 → y = z) :
    ColumnBound v na c f := by
  apply of_sum
  by_cases hall : ∀ y, f y = 0
  · simpa [hall]
  push Not at hall
  obtain ⟨y, hy⟩ := hall
  rw [Finset.sum_eq_single y]
  · exact h y
  · intro z _ ne
    rw [show f z = 0 by by_contra hz; exact ne (hu z y hz hy), map_zero]
  · simp

end ColumnBound

structure QPrice (S : Type) {K : Type} [Field K] (v : AbsoluteValue K ℝ) (na : Bool) (k : ℝ) where
  val {X : Type} [Finite X] (L : Layout S X) (T : X → K) : WithBot ℝ
  val_eq_bot {X : Type} [Finite X] {L : Layout S X} {T : X → K} :
    val L T = ⊥ ↔ T = 0
  val_tmul {X Y : Type} [Finite X] [Finite Y]
      (L : Layout S X) (M : Layout S Y) (T U) :
    val (L.prod M) (tmul T U) = val L T + val M U
  val_smul {X : Type} [Finite X] (L : Layout S X) (c : K) (T) :
    val L (c • T) = scaleBot k (logBot (v c)) + val L T
  mono_kernel {X Y : Type} [Fintype X] [Fintype Y]
      {L : Layout S X} {M : Layout S Y} {T U}
      {f : X × Y → K} (hf : (L.prod M).Pure f)
      (hi : ∀ x, ColumnBound v na 1 (fun y => f (x, y)))
      (h : ∀ y, U y = ∑ x, T x * f (x, y)) :
    val M U ≤ val L T
  binary (s : Finset S) (hs : s.Nonempty) :
    ∃ c : ℝ, ∀ {X : Type} [Finite X] (L : Layout S X), L.supp ⊆ s →
      ∀ T U, val L (T + U) ≤ max (val L T) (val L U) + ↑c

namespace QPrice

open scoped Classical

variable {S K X Y Z : Type} [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}
  (P : QPrice S v na k)

def real [Finite X] (L : Layout S X) (T : X → K) : ℝ :=
  (P.val L T).unbotD 0

def width (s : Finset S) : ℝ :=
  P.real (Layout.shared (Subtype.val : s → S) Bool) (shared s Bool K) / Real.log 2

section Basic
variable [Finite X] [Finite Y]

@[simp] lemma val_zero (L : Layout S X) : P.val L 0 = ⊥ := P.val_eq_bot.mpr rfl

lemma val_eq_real (L : Layout S X) {T : X → K} (hT : T ≠ 0) :
    P.val L T = ↑(P.real L T) := by
  unfold real
  have h : P.val L T ≠ ⊥ := P.val_eq_bot.not.mpr hT
  cases e : P.val L T
  · exact (h e).elim
  · rfl

lemma val_le_of_pull_mul {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K}
    {f : Y → X} {g : Y → K}
    (hf : M.Local L f) (hinj : Function.Injective f) (hg : M.Pure g) (hi : ∀ y, v (g y) ≤ 1)
    (h : ∀ y, U y = T (f y) * g y) :
    P.val M U ≤ P.val L T := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  refine P.mono_kernel ((hg.pull (L.local_snd M)).mul
    (Layout.pure_eq (L.local_fst M) (hf.comp (L.local_snd M)))) ?_ ?_
  · intro x
    refine ColumnBound.of_single zero_le_one ?_ ?_
    · intro y; by_cases hxy : x = f y <;> simp [hxy, hi]
    · intro y z hy hz
      have ey : x = f y := by by_contra hn; simp [hn] at hy
      have ez : x = f z := by by_contra hn; simp [hn] at hz
      exact hinj (ey.symm.trans ez)
  · intro y; simp [h]

lemma val_le_of_pull {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K}
    {f : Y → X} (hf : M.Local L f) (hinj : Function.Injective f)
    (h : ∀ y, U y = T (f y)) : P.val M U ≤ P.val L T :=
  P.val_le_of_pull_mul hf hinj (M.pure_const 1) (by simp) (by simpa)

lemma val_pull_le {L : Layout S X} {M : Layout S Y} (T : X → K)
    {f : Y → X} (hf : M.Local L f) (hinj : Function.Injective f) :
    P.val M (T ∘ f) ≤ P.val L T :=
  P.val_le_of_pull hf hinj fun _ => rfl

lemma val_equiv {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K} (e : X ≃ Y)
    (he : L.Local M e) (h : ∀ x, T x = U (e x)) :
    P.val L T = P.val M U :=
  le_antisymm (P.val_le_of_pull he e.injective h)
    (P.val_le_of_pull he.symm e.symm.injective fun y => by rw [h, e.apply_symm_apply])

end Basic

lemma val_le_of_push [Fintype X] [Finite Y] [DecidableEq Y]
    {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K} {f : X → Y}
    (hf : L.Local M f) (h : ∀ y, U y = ∑ x, if f x = y then T x else 0) :
    P.val M U ≤ P.val L T := by
  let := Fintype.ofFinite Y
  exact P.mono_kernel (Layout.pure_eq (hf.comp (L.local_fst M)) (L.local_snd M))
    (by intro x; apply ColumnBound.of_sum; simp) (by simp [h])

section Const
variable [Finite X]

lemma val_one (L : Layout S X) [Nonempty X] [Subsingleton X] :
    P.val L (fun _ => 1) = 0 := by
  let T : X → K := fun _ => 1
  change P.val L T = 0
  have hT : T ≠ 0 := fun h => one_ne_zero (congrFun h (Classical.arbitrary X))
  have h : P.val (L.prod L) (tmul T T) = P.val L T :=
    le_antisymm
      (P.val_le_of_pull (L.local_fst L) (fun _ _ _ => Subsingleton.elim ..) fun _ => mul_one _)
      (P.val_le_of_pull (L.local_id.prod L.local_id)
        (fun _ _ _ => Subsingleton.elim ..) fun _ => (mul_one _).symm)
  rw [P.val_tmul, P.val_eq_real L hT, ← WithBot.coe_add, WithBot.coe_eq_coe] at h
  rw [P.val_eq_real L hT, add_eq_left.mp h]
  rfl

lemma val_const (L : Layout S X) (c : K) [Nonempty X] [Subsingleton X] :
    P.val L (fun _ => c) = scaleBot k (logBot (v c)) := by
  rw [show (fun _ : X => c) = c • fun _ => (1 : K) from funext fun _ => (mul_one _).symm,
    P.val_smul, P.val_one, add_zero]

lemma entry_le_val (L : Layout S X) (T : X → K) (x : X) :
    scaleBot k (logBot (v (T x))) ≤ P.val L T := by
  rw [← P.val_const (Layout.subsingle S Unit)]
  exact P.val_pull_le T ((Layout.subsingle S Unit).local_const L x)
    (fun _ _ _ => Subsingleton.elim ..)

lemma val_delta_mul [DecidableEq X] (L : Layout S X) (x : X) (c : K) :
    P.val L (fun y => if y = x then c else 0) = scaleBot k (logBot (v c)) :=
  le_antisymm (by
    let U := Layout.subsingle S Unit
    rw [← P.val_const U]
    exact P.val_le_of_push (U.local_const L x) (by simp [eq_comm]))
    (by simpa using P.entry_le_val L (fun y => if y = x then c else 0) x)

end Const

lemma val_tpi {I : Type} [Fintype I] {A : I → Type} [∀ i, Finite (A i)]
    (L : ∀ i, Layout S (A i)) (T) :
    P.val (Layout.pi L) (tpi T) = ∑ i, P.val (L i) (T i) := by
  rcases isEmpty_or_nonempty I with h | ⟨⟨i⟩⟩
  · rw [Fintype.sum_empty]
    rw [show tpi T = fun _ => 1 from funext (fun x => Fintype.prod_empty _)]
    exact P.val_one _
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i,
    ← val_tpi (fun j : {j // j ≠ i} => L j) (fun j => T j),
    ← P.val_tmul]
  refine P.val_equiv (Equiv.piSplitAt i A)
    (fun _ _ _ h => ⟨h i, fun j => h j⟩)
    (fun x => Fintype.prod_eq_mul_prod_subtype_ne _ _)
termination_by Fintype.card I
decreasing_by exact Fintype.card_subtype_lt (x := i) (· rfl)

lemma val_tpow [Finite X] (L : Layout S X) (T) (n : ℕ) :
    P.val (L.pow n) (tpow T n) = n • P.val L T := by
  simp [Layout.pow, tpow, val_tpi]

-- === Width ===

section Width
variable {I : Type} [Finite I] (a : I → S) (A B : Type) [Nonempty A] [Nonempty B]

lemma shared_nonneg [Finite A] :
    0 ≤ P.val (Layout.shared a A) (shared I A K) := by
  simpa [shared, logBot, scaleBot] using P.entry_le_val (Layout.shared a A) (shared I A K)
    (fun _ => Classical.arbitrary A)

lemma shared_real [Finite A] :
    P.val (Layout.shared a A) (shared I A K) =
      ↑(P.real (Layout.shared a A) (shared I A K)) := by
  apply P.val_eq_real
  exact mt P.val_eq_bot.mpr (ne_bot_of_le_ne_bot (by simp) (shared_nonneg P a A))

variable [Fintype A] [Fintype B]

private lemma compr (m n : ℕ)
    (h : ↑m * Real.log (Fintype.card A) ≤ ↑n * Real.log (Fintype.card B)) :
    ↑m * P.real (Layout.shared a A) (shared I A K) ≤
      ↑n * P.real (Layout.shared a B) (shared I B K) := by
  rw [← Real.log_pow, ← Real.log_pow,
    Real.log_le_log_iff (by positivity) (by positivity)] at h
  obtain ⟨e⟩ : Nonempty ((Fin m → A) ↪ (Fin n → B)) := by
    apply Function.Embedding.nonempty_of_card_le
    simp only [Fintype.card_fun, Fintype.card_fin]
    exact_mod_cast h
  rw [← nsmul_eq_mul, ← nsmul_eq_mul, ← WithBot.coe_le_coe, WithBot.coe_nsmul,
    WithBot.coe_nsmul, ← shared_real, ← shared_real, ← P.val_tpow, ← P.val_tpow]
  let f (x : Fin m → I → A) j i := e (fun r => x r i) j
  refine P.val_le_of_pull (f := f) ?_ ?_ ?_
  · intro s x y h j i he
    exact congrFun (congrArg e (funext (fun r => h r i he))) j
  · intro x y h
    exact funext fun r => funext fun i => congrFun (e.injective (funext fun j =>
      congrFun (congrFun h j) i)) r
  · intro x
    simp only [tpow_apply, shared, Finset.prod_boole, Finset.mem_univ, forall_true_left]
    exact if_congr
      ⟨fun h j i i' => congrFun (congrArg e (funext (fun r => h r i i'))) j,
       fun h r i i' => congrFun (e.injective (funext (fun j => h j i i'))) r⟩ rfl rfl

private lemma lin {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hb : 0 ≤ b)
    (h : ∀ m n : ℕ, m * x ≤ n * y → m * a ≤ n * b)
    (h' : ∀ n m : ℕ, n * y ≤ m * x → n * b ≤ m * a) :
    a = b / y * x := by
  by_contra hn
  obtain ⟨m, hm⟩ := exists_nat_gt (b / |a - b / y * x|)
  rw [div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hn)),
    ← abs_of_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m), ← abs_mul] at hm
  let n := ⌊(m : ℝ) * x / y⌋₊
  have lo : ↑n ≤ (m : ℝ) * x / y := Nat.floor_le (by positivity)
  have hi : (m : ℝ) * x / y ≤ ↑n.succ := by
    rw [Nat.cast_succ]
    exact (Nat.lt_floor_add_one _).le
  have l := h' n m ((le_div_iff₀ hy).mp lo)
  have u := h m n.succ ((div_le_iff₀ hy).mp hi)
  rw [Nat.cast_succ] at u hi
  apply not_le_of_gt hm
  rw [abs_le]
  rw [div_eq_mul_inv] at hi lo ⊢
  constructor
  · linarith only [l, mul_le_mul_of_nonneg_right hi hb]
  · linarith only [u, mul_le_mul_of_nonneg_right lo hb]

end Width

lemma width_nonneg (s : Finset S) : 0 ≤ P.width s := by
  have h := P.shared_nonneg (Subtype.val : s → S) Bool
  rw [shared_real, ← WithBot.coe_zero, WithBot.coe_le_coe] at h
  exact div_nonneg h (Real.log_pos one_lt_two).le

lemma val_shared (s : Finset S) (A : Type) [Fintype A] [Nonempty A] :
    P.val (Layout.shared (Subtype.val : s → S) A) (shared s A K) =
      ↑(P.width s * Real.log (Fintype.card A)) := by
  let a := (Subtype.val : s → S)
  rw [shared_real, width]
  have h := shared_nonneg P a Bool
  rw [shared_real, ← WithBot.coe_zero, WithBot.coe_le_coe] at h
  exact congrArg _ (lin
    (Real.log_nonneg (by exact_mod_cast (Fintype.card_pos (α := A))))
    (Real.log_pos one_lt_two) h
    (by simpa using compr P a A Bool) (by simpa using compr P a Bool A))

-- === Push & Block ===

lemma local_extend {I : Type} {L : Layout S X} {M : Layout S Y} [Nonempty Y]
    (Pr : I → Prop) (f : I → X) (g : I → Y)
    (h : ∀ s i j, Pr i → Pr j → L.rel s (f i) (f j) → M.rel s (g i) (g j)) :
    ∃ fn : X → Y, L.Local M fn ∧ ∀ i, Pr i → fn (f i) = g i := by
  let y := Classical.arbitrary Y
  have hh (s) (l : L.Leg s) :
      ∃ z, ∀ i, Pr i → L.coord s (f i) = l → M.rel s z (g i) := by
    by_cases hex : ∃ i, Pr i ∧ L.coord s (f i) = l
    · obtain ⟨i, hi, e⟩ := hex
      exact ⟨g i, fun j hj e' => h s i j hi hj ((L.coord_eq_iff ..).mp (e.trans e'.symm))⟩
    · exact ⟨y, fun i hi e => (hex ⟨i, hi, e⟩).elim⟩
  choose z hz using hh
  choose fn hfn using fun x => M.glue y (fun s => z s (L.coord s x))
  refine ⟨fn, fun s a b h => ?_, fun i hi => ?_⟩
  · refine M.trans (hfn a s) ?_
    rw [(L.coord_eq_iff ..).mpr h]
    exact M.symm (hfn b s)
  · exact M.separate fun s => M.trans (hfn _ s) (hz s _ i hi rfl)

lemma vpush_shared {I J : Type} [Nonempty J] (K : Type) [Field K] :
    vpush (fun i (_ : J) => i) (fun _ => 1) = shared J I K := by
  let j := Classical.arbitrary J
  funext x
  unfold shared
  split
  · rename_i h
    have hef : Function.Injective (fun i : I => fun _ : J => i) :=
      fun _ _ e => congrFun e j
    have e : x = fun _ => x j := funext fun _ => h _ _
    rw [e]
    exact vpush_injective _ hef _ _
  · rename_i h
    apply vpush_of_notMem
    rintro ⟨i, rfl⟩
    exact h (fun _ _ => rfl)

lemma val_push_le [Finite X] [Finite Y] {L : Layout S X} {M : Layout S Y}
    {f : X → Y} (hf : L.Local M f) (T : X → K) :
    P.val M (vpush f T) ≤ P.val L T := by
  let := Fintype.ofFinite X
  exact P.val_le_of_push hf (vpush_apply _ _)

lemma val_push_le_push {I : Type} [Finite X] [Finite Y] [Finite I]
    {L : Layout S X} {M : Layout S Y}
    (t : I → K) (f : I → X) (g : I → Y)
    (h : ∀ s i j, t i ≠ 0 → t j ≠ 0 →
      L.rel s (f i) (f j) → M.rel s (g i) (g j)) :
    P.val M (vpush g t) ≤ P.val L (vpush f t) := by
  rcases isEmpty_or_nonempty Y with hY | hY
  · rw [show vpush g t = 0 from funext fun y => isEmptyElim y, P.val_zero]
    exact bot_le
  obtain ⟨fn, hfn, e⟩ := local_extend _ f g h
  have eq : vpush g t = vpush fn (vpush f t) := by
    let := Fintype.ofFinite I
    rw [vpush_push]
    funext y
    rw [vpush_apply, vpush_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases ht : t i = 0
    · simp [ht]
    · rw [Function.comp_apply, e i ht]
  rw [eq]
  exact P.val_push_le hfn _

lemma val_copies {I : Type} [Finite X] [Fintype I] {L : Layout S X} {s : Finset S}
    {T : I → X → K} (hs : s.Nonempty) (hL : L.supp ⊆ s) [Nonempty I] (R : X → K)
    (copies : ∀ i, ∃ e : X ≃ X, L.Local L e ∧ ∀ x, T i (e x) = R x) :
    let y := P.val L R + ↑(P.width s * Real.log (Fintype.card I))
    P.val L (∑ i, T i) ≤ y ∧
      (IsBlock s L T → y ≤ P.val L (∑ i, T i)) := by
  dsimp only
  let := Fintype.ofFinite X
  have : Nonempty (↥s) := hs.to_subtype
  choose e loc eq using copies
  let r := tmul R (fun _ : I => 1)
  have h : (∑ i, T i) = vpush (fun q => e q.2 q.1) r := by
    funext x
    rw [Finset.sum_apply, vpush_apply, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [r, tmul_apply, mul_one, Equiv.apply_eq_iff_eq_symm_apply,
      Fintype.sum_ite_eq']
    rw [← eq i, Equiv.apply_symm_apply]
  have h' : tmul R (shared s I K) =
      vpush (Prod.map id (fun i (_ : s) => i)) r := by
    rw [vpush_tmul, vpush_id, vpush_shared]
  rw [h, ← P.val_shared s I, ← P.val_tmul, h']
  constructor
  · apply P.val_push_le_push
    rintro a ⟨x, i⟩ ⟨y, j⟩ _ _ hr
    by_cases ha : a ∈ s
    · obtain rfl : i = j := hr.2 ⟨a, ha⟩ rfl
      exact loc i a hr.1
    · exact L.rel_of_notMem (fun h => ha (hL h)) _ _
  · intro hb
    apply P.val_push_le_push
    rintro a ⟨x, i⟩ ⟨y, j⟩ hi hj hr
    by_cases ha : a ∈ s
    · have he := hb a ha i j _ _ hr
      rw [eq, eq] at he
      simp only [r, tmul_apply, mul_one] at hi hj
      obtain rfl := he hi hj
      exact ⟨by simpa using (loc i).symm a hr, fun _ _ => rfl⟩
    · exact ⟨L.rel_of_notMem (fun h => ha (hL h)) _ _,
        fun b e => (ha (e ▸ b.property)).elim⟩

lemma val_block_subtype {I : Type} [Finite X] [Fintype I] {L : Layout S X} {s : Finset S}
    {T : I → X → K} (hs : s.Nonempty) (hb : IsBlock s L T)
    (Pr : I → Prop) [DecidablePred Pr] :
    P.val L (∑ i : {i // Pr i}, T i) ≤ P.val L (∑ i, T i) := by
  obtain ⟨a, ha⟩ := hs
  let keep (l : L.Leg a) := ∃ i, Pr i ∧ ∃ x, T i x ≠ 0 ∧ L.coord a x = l
  let f x : K := if keep (L.coord a x) then 1 else 0
  have hf : L.At a f := (L.at_coord a).then_apply (fun l => if keep l then 1 else 0)
  refine P.val_le_of_pull_mul L.local_id Function.injective_id hf.pure ?_ ?_
  · intro x; dsimp only [f]; split <;> simp
  · intro x
    rw [id_eq, Finset.sum_apply, Finset.sum_apply, Finset.sum_mul,
      ← Finset.sum_subtype (p := Pr) (Finset.univ.filter Pr) (by simp) (fun i => T i x),
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : T i x = 0
    · simp [h]
    have he : keep (L.coord a x) ↔ Pr i := by
      refine ⟨?_, fun hp => ⟨i, hp, x, h, rfl⟩⟩
      rintro ⟨j, hj, y, hy, e⟩
      obtain rfl := hb a ha j i y x ((L.coord_eq_iff ..).mp e) hy h
      exact hj
    simp [f, he, mul_ite]

-- === Crude ===

private def Binary (s : Finset S) (c : ℝ) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout S X), L.supp ⊆ s →
    ∀ t u, P.val L (t + u) ≤ max (P.val L t) (P.val L u) + ↑c

private lemma binary_pow {I : Type} {s : Finset S} {c : ℝ}
    (h : Binary P s c) [Finite X] (L : Layout S X)
    (hL : L.supp ⊆ s) (t : I → X → K) {b : WithBot ℝ}
    (ht : ∀ i, P.val L (t i) ≤ b) {n : ℕ} {A : Finset I} (hA : A.card ≤ 2 ^ n) :
    P.val L (∑ i ∈ A, t i) ≤ b + ↑(n * c) := by
  induction n generalizing A with
  | zero =>
    rw [pow_zero] at hA
    simp only [Nat.cast_zero, zero_mul, WithBot.coe_zero, add_zero]
    rcases Nat.eq_zero_or_pos A.card with he | hp
    · rw [Finset.card_eq_zero.mp he, Finset.sum_empty, P.val_zero]
      exact bot_le
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (show A.card = 1 by omega)
    simpa using ht i
  | succ n ih =>
    obtain ⟨B, _, hB, eB⟩ := Finset.exists_subsuperset_card_eq
      (Finset.empty_subset A) (by simp) (min_le_right (2 ^ n) A.card)
    rw [pow_succ] at hA
    rw [← Finset.sum_sdiff hB, Nat.cast_succ, add_mul, one_mul, WithBot.coe_add,
      ← add_assoc]
    apply (h L hL ..).trans
    exact add_le_add
      (max_le (ih (by rw [Finset.card_sdiff_of_subset hB]; omega)) (ih (by omega)))
      le_rfl

lemma crude (s : Finset S) (hs : s.Nonempty) :
    ∃ c : ℝ, 0 ≤ c ∧
      ∀ {X I : Type} [Finite X] [Fintype I] {L : Layout S X},
        L.supp ⊆ s →
        ∀ (T : I → X → K) {b : WithBot ℝ}, (∀ i, P.val L (T i) ≤ b) →
          P.val L (∑ i, T i) ≤ b + ↑(c * Real.log (Fintype.card I)) := by
  obtain ⟨c₀, h₀⟩ := P.binary s hs
  let c := max 0 c₀
  have hc : 0 ≤ c := le_max_left ..
  have h : Binary P s c :=
    fun L hL t u => (h₀ L hL t u).trans
      (add_le_add le_rfl (WithBot.coe_le_coe.mpr (le_max_right ..)))
  have pos := Real.log_pos one_lt_two
  refine ⟨2 * c / Real.log 2, by positivity, ?_⟩
  intro X I _ _ L hL t b ht
  suffices ∃ n : ℕ, Fintype.card I ≤ 2 ^ n ∧
      ↑n * Real.log 2 ≤ 2 * Real.log (Fintype.card I) by
    obtain ⟨n, hn, en⟩ := this
    apply (binary_pow P h L hL t ht (n := n) (by simpa)).trans
    refine add_le_add le_rfl (WithBot.coe_le_coe.mpr ?_)
    rw [div_mul_eq_mul_div, le_div_iff₀ pos, mul_right_comm _ c, mul_right_comm 2 c]
    exact mul_le_mul_of_nonneg_right en hc
  rcases lt_or_ge (Fintype.card I) 2 with hI | hI
  · refine ⟨0, by rw [pow_zero]; omega, ?_⟩
    rcases (show Fintype.card I = 0 ∨ Fintype.card I = 1 by omega) with e | e <;> simp [e]
  obtain ⟨n, lo, hi⟩ := exists_nat_pow_near (show 1 ≤ Fintype.card I by omega) one_lt_two
  refine ⟨n + 1, hi.le, ?_⟩
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← Real.log_pow, two_mul]
  exact add_le_add (Real.log_le_log (by positivity) (by exact_mod_cast lo))
    (Real.log_le_log (by positivity) (by exact_mod_cast hI))

-- === Direct ===

private lemma expBot_nsmul (x : WithBot ℝ) (n : ℕ) : expBot (n • x) = expBot x ^ n := by
  simpa using expBot_sum (Finset.range n) (fun _ => x)

private lemma le_of_log_types (I : Type) [Fintype I] {x y : WithBot ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ n : ℕ, n • x ≤ n • y + ↑(c * Real.log (Fintype.card (I → Fin (n + 1))))) :
    x ≤ y := by
  rw [← expBot_le_expBot]
  apply le_of_slow I (expBot_nonneg y) hc
  intro n
  rw [mul_comm c, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), rpow_bits,
    Real.rpow_def_of_pos (by positivity)]
  rw [mul_comm (Real.log _) c, ← expBot_coe, ← expBot_nsmul, ← expBot_nsmul,
    ← expBot_add, expBot_le_expBot]
  exact h n

private abbrev word {I : Type} {n : ℕ} (T : I → X → K) (f : Fin n → I) := tpi (fun j => T (f j))

private lemma pow_expand {I : Type} [Fintype I] (T : I → X → K) (n : ℕ) :
    tpow (∑ i, T i) n = ∑ f, word T f := by
  funext x
  simp [word, Fintype.prod_sum]

private lemma word_copy {I : Type} {n : ℕ} (L : Layout S X) (T : I → X → K)
    {f g : Fin n → I} (h : wordType f = wordType g) :
    ∃ b : (Fin n → X) ≃ (Fin n → X), (L.pow n).Local (L.pow n) b ∧
      ∀ x, word T g (b x) = word T f x := by
  obtain ⟨e, he⟩ := perm_of_wordType_eq h.symm
  refine ⟨Equiv.arrowCongr e.symm (Equiv.refl X),
    fun _ _ _ h j => h _, fun x => ?_⟩
  change (∏ j, T (g j) (x (e j))) = ∏ j, T (f j) (x j)
  exact Fintype.prod_equiv e _ _ (fun j => by simp only [he])

private abbrev Fiber {I : Type} {n : ℕ} (a : I → Fin (n + 1)) := {f // wordType f = a}

private def pot {I : Type} [Finite X] [Fintype I] {n : ℕ}
    (w : ℝ) (L : Layout S X) (T : I → X → K) (a : I → Fin (n + 1)) :=
  soft w fun f : Fiber a => P.val (L.pow n) (word T f.val)

private lemma soft_expand {I : Type} [Finite X] [Fintype I]
    (w : ℝ) (L : Layout S X) (T : I → X → K) (n : ℕ) :
    n • soft w (fun i => P.val L (T i)) =
      soft w (fun a : I → Fin (n + 1) => pot P w L T a) := by
  rw [nsmul_soft]
  simp only [pot, word, Layout.pow, P.val_tpi]
  exact soft_fiberwise w wordType _

private lemma pot_eq {I : Type} [Finite X] [Fintype I] {n : ℕ}
    (w : ℝ) (L : Layout S X) (T : I → X → K)
    {a : I → Fin (n + 1)} (f : Fiber a) :
    pot P w L T a = P.val (L.pow n) (word T f.val) +
      ↑(w * Real.log (Fintype.card (Fiber a))) := by
  have : Nonempty (Fiber a) := ⟨f⟩
  rw [pot, ← soft_const]
  refine congrArg _ (funext fun g => ?_)
  have h := f.property.trans g.property.symm
  obtain ⟨e, he, eq⟩ := word_copy L T h
  exact (P.val_equiv e he (fun x => (eq x).symm)).symm

private lemma word_block {I : Type} {n : ℕ} {s : Finset S} {L : Layout S X} {T : I → X → K}
    (hb : IsBlock s L T) : IsBlock s (L.pow n) (word T) := by
  intro a ha i j x y r hx hy
  simp only [word, tpi_apply, Ne, Finset.prod_eq_zero_iff, not_exists, Finset.mem_univ,
    true_and] at hx hy
  exact funext (fun k => hb a ha _ _ _ _ (r k) (hx k) (hy k))

lemma direct {I : Type} [Finite X] [Fintype I] {s : Finset S}
    {L : Layout S X} {T : I → X → K} (hs : s.Nonempty)
    (hL : L.supp ⊆ s) (hb : IsBlock s L T) :
    P.val L (∑ i, T i) = soft (P.width s) (fun i => P.val L (T i)) := by
  have hfold : P.val L (∑ i, T i) ≤ soft (P.width s) (fun i => P.val L (T i)) := by
    obtain ⟨c, hc, h⟩ := P.crude s hs
    have hw := P.width_nonneg s
    refine le_of_log_types I hc fun n => ?_
    rw [← P.val_tpow, pow_expand, ← Fintype.sum_fiberwise wordType, soft_expand]
    have hLn := (L.supp_pow n).trans hL
    refine h hLn _ fun a => le_trans ?_ (le_soft hw _ a)
    rcases isEmpty_or_nonempty (Fiber a) with he | hn
    · rw [Fintype.sum_empty, P.val_zero]; exact bot_le
    let f := Classical.choice hn
    rw [pot_eq P _ _ _ f]
    exact (P.val_copies hs hLn _ (fun g : Fiber a =>
      word_copy L T (f.property.trans g.property.symm))).1
  apply le_antisymm hfold
  have hw := P.width_nonneg s
  refine le_of_log_types I hw fun n => ?_
  rw [soft_expand, ← P.val_tpow, pow_expand]
  refine soft_le_add_log_card hw fun a => ?_
  rcases isEmpty_or_nonempty (Fiber a) with he | hn
  · rw [pot, soft_empty]; exact bot_le
  let f := Classical.choice hn
  rw [pot_eq P _ _ _ f]
  have hLn := (L.supp_pow n).trans hL
  have hbn := word_block (n := n) hb
  refine le_trans ?_ (P.val_block_subtype hs hbn (fun g => wordType g = a))
  exact (P.val_copies hs hLn _ (fun g : Fiber a =>
    word_copy L T (f.property.trans g.property.symm))).2
    (fun b h i j x y r hx hy => Subtype.ext (hbn b h i j x y r hx hy))

-- === Diagonal, Bounds & toUnitPrice ===

lemma diagonal {I : Type} [Fintype I] {s : Finset S} (hs : s.Nonempty) (t : I → K) :
    P.val (Layout.shared (Subtype.val : s → S) I) (vpush (fun i _ => i) t) =
      soft (P.width s) (fun i => scaleBot k (logBot (v (t i)))) := by
  have eq : vpush (fun i (_ : s) => i) t =
      ∑ i, fun x => if x = fun _ => i then t i else 0 := by
    funext x
    simp [vpush_apply, eq_comm]
  rw [eq, P.direct hs]
  · simp only [P.val_delta_mul]
  · exact (Layout.supp_pi _).trans (Set.iUnion_subset fun i =>
      (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr i.property))
  · intro a ha i j x y h hx hy
    have ex : x = fun _ => i := by by_contra n; exact hx (ite_eq_right n)
    have ey : y = fun _ => j := by by_contra n; exact hy (ite_eq_right n)
    subst x y
    exact h ⟨a, ha⟩ rfl

lemma val_label {I : Type} [Finite X] [Fintype I] {L : Layout S X} {s : Finset S}
    (hs : s.Nonempty) (f : I → X) (t : I → K)
    (h : ∀ a i j, L.rel a (f i) (f j) ↔ (a ∈ s → i = j)) :
    P.val L (vpush f t) = soft (P.width s) (fun i => scaleBot k (logBot (v (t i)))) := by
  rw [← P.diagonal hs]
  apply le_antisymm
  · apply P.val_push_le_push
    intro a i j _ _ hr
    by_cases ha : a ∈ s
    · obtain rfl : i = j := hr ⟨a, ha⟩ rfl
      exact L.refl ..
    · exact (h a i j).mpr (fun h' => (ha h').elim)
  · apply P.val_push_le_push
    intro a i j _ _ hr b e
    subst a
    exact (h b i j).mp hr b.property

lemma bounded_kernel [Fintype X] [Fintype Y] {L : Layout S X} {M : Layout S Y}
    {T : X → K} {U : Y → K} {f : X × Y → K}
    (c : K) (hf : (L.prod M).Pure f)
    (hi : ∀ x, ColumnBound v na (v c) (fun y => f (x, y)))
    (h : ∀ y, U y = ∑ x, T x * f (x, y)) :
    P.val M U ≤ scaleBot k (logBot (v c)) + P.val L T := by
  by_cases hc : c = 0
  · have h0 x y : f (x, y) = 0 := by
      have : v (f (x, y)) ≤ v c := by
        cases na
        · exact (Finset.single_le_sum (f := fun y => v (f (x, y)))
            (fun _ _ => v.nonneg _) (Finset.mem_univ y)).trans (ColumnBound.false_iff.mp (hi x))
        · exact ColumnBound.true_iff.mp (hi x) y
      rw [hc, map_zero] at this
      exact v.eq_zero.mp (le_antisymm this (v.nonneg _))
    rw [show U = 0 from funext fun y => by simp [h, h0], P.val_zero]
    exact bot_le
  rw [← P.val_smul]
  refine P.mono_kernel (((L.prod M).pure_const c⁻¹).mul hf) ?_ ?_
  · intro x
    cases na
    · rw [ColumnBound.false_iff]
      simp only [map_mul, map_inv₀, ← Finset.mul_sum]
      rw [inv_mul_le_iff₀ (v.pos hc), mul_one]
      exact ColumnBound.false_iff.mp (hi x)
    · rw [ColumnBound.true_iff]
      intro y
      rw [map_mul, map_inv₀, inv_mul_le_iff₀ (v.pos hc), mul_one]
      exact ColumnBound.true_iff.mp (hi x) y
  · intro y
    rw [h]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, mul_mul_mul_comm, mul_inv_cancel₀ hc, one_mul]

lemma na_kernel (p : QPrice S v true k) [Fintype X] [Fintype Y]
    {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K}
    {f : X × Y → K} {b : WithBot ℝ} (hf : (L.prod M).Pure f)
    (hi : ∀ i, scaleBot k (logBot (v (f i))) ≤ b)
    (h : ∀ y, U y = ∑ x, T x * f (x, y)) :
    p.val M U ≤ b + p.val L T := by
  rcases isEmpty_or_nonempty (X × Y) with hem | hn
  · rw [show U = 0 from funext fun y => by
      rw [h, Finset.sum_eq_zero (fun x _ => isEmptyElim (x, y))]
      rfl, p.val_zero]
    exact bot_le
  · obtain ⟨i, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => v (f i))
      Finset.univ_nonempty
    exact (p.bounded_kernel (f i) hf (fun x => ColumnBound.true_iff.mpr
      (fun y => hmax (x, y) (Finset.mem_univ _))) h).trans (add_le_add (hi i) le_rfl)

lemma width_singleton_na (p : QPrice S v true k) (a : S) : p.width {a} = 0 := by
  apply le_antisymm _ (p.width_nonneg _)
  rw [← mul_le_mul_iff_of_pos_right (Real.log_pos one_lt_two), zero_mul]
  have hpv : p.val (Layout.atom a Bool) (fun _ => (1 : K)) = ↑(p.width {a} * Real.log 2) := by
    have := p.val_label (L := Layout.atom a Bool) (s := {a}) (by simp) id (fun _ => (1 : K)) (by simp)
    rw [vpush_id, soft_const] at this
    simpa [scaleBot] using this
  let L := Layout.subsingle S Unit
  have h : ↑(p.width {a} * Real.log 2) ≤ scaleBot k (logBot (v (1 : K))) := by
    rw [← hpv, ← add_zero (scaleBot ..), ← p.val_one L]
    exact p.bounded_kernel (1 : K) ((L.prod (Layout.atom a Bool)).pure_const 1)
      (fun _ => by simp) (by simp)
  rw [map_one, logBot_one, scaleBot_zero, ← WithBot.coe_zero, WithBot.coe_le_coe] at h
  exact h

def toUnitPrice (p : QPrice S v true 1) (hv : IsNonarchimedean v) :
    Price p.width v where
  val := p.val
  ultra := hv
  val_eq_bot := p.val_eq_bot
  val_tmul := p.val_tmul
  val_smul L c T := by rw [p.val_smul, scaleBot_one]
  mono_kernel := by
    intro X Y _ _ L M T U f hf hi h
    let := Fintype.ofFinite Y
    refine (p.na_kernel (b := 0) hf ?_ h).trans (zero_add _).le
    intro i
    rw [scaleBot_one, ← logBot_one]
    exact logBot_mono (v.nonneg _) (hi i)
  width_nonneg s _ := p.width_nonneg s
  width_singleton := p.width_singleton_na
  direct := p.direct

lemma val_wire (p : QPrice S v na k) (a b : S) (A : Type) [Finite A] [Nonempty A] :
    p.val (Layout.wire a b A) (wire A K) = ↑(p.width {a, b} * Real.log (Nat.card A)) := by
  let := Fintype.ofFinite A
  have h : wire A K = vpush (fun x => (x, x)) (fun _ => (1 : K)) := by
    funext ⟨x, y⟩
    simp [vpush_apply, wire, ite_and]
  rw [h, Nat.card_eq_fintype_card]
  have := p.val_label (L := Layout.wire a b A) (s := {a, b}) (by simp)
    (fun x : A => (x, x)) (fun _ => (1 : K)) (by simp [Layout.wire, or_imp])
  rw [soft_const] at this
  simpa [scaleBot] using this

end QPrice

end Conjectures.Bsd.ShaStarEuclideanOfFlatsV1
