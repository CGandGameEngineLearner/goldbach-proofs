import Mathlib
import Conjectures.Bsd.ShaStarGrowStepV1.P00Ifaces
import Conjectures.Bsd.ShaStarGrowStepV1.ScC01SoftView

noncomputable section

namespace Conjectures.Bsd.SgCapacityScreenV1.P

open Conjectures.Bsd.ShaAvInitialBaseV1
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis
open Conjectures.Bsd.SgCapacityScreenV1
open Filter Topology
open scoped Classical

-- === FlexPrice helpers ===





open scoped Classical

variable {S K X Y Z : Type} [Field K] {v : AbsoluteValue K ℝ}

lemma trivAV_apply (x : K) : trivAV K x = if x = 0 then 0 else 1 := rfl

lemma trivAV_eq_one {x : K} (hx : x ≠ 0) : trivAV K x = 1 := ite_eq_right hx

lemma trivAV_le_one (x : K) : trivAV K x ≤ 1 := by
  simp only [trivAV_apply]; split <;> simp

lemma trivAV_ultra' (K : Type) [Field K] : IsNonarchimedean (trivAV K) := by
  intro x y
  by_cases hx : x = 0
  · simp [hx]
  exact (trivAV_le_one _).trans ((trivAV_eq_one hx).symm.le.trans (le_max_left ..))


variable (P : FlexPrice S v)

section

variable [Finite X] [Finite Y]

@[simp]
lemma fp_val_zero (L : Layout S X) : P.val L 0 = ⊥ := P.val_eq_bot.mpr rfl

@[simp]
lemma fp_real_zero (L : Layout S X) : P.real L 0 = 0 := by simp [FlexPrice.real]

lemma fp_val_eq_real (L : Layout S X) {T : X → K} (hT : T ≠ 0) :
    P.val L T = ↑(P.real L T) := by
  unfold FlexPrice.real
  have h : P.val L T ≠ ⊥ := P.val_eq_bot.not.mpr hT
  cases e : P.val L T
  · exact (h e).elim
  · rfl

lemma fp_val_le_real (L : Layout S X) (T) : P.val L T ≤ ↑(P.real L T) := by
  rcases eq_or_ne T 0 with rfl | h
  · simp
  rw [fp_val_eq_real P L h]

lemma fp_val_le_of_pull_mul {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K}
    {f : Y → X} {g : Y → K}
    (hf : M.Local L f) (hg : M.Pure g) (hi : ∀ y, v (g y) ≤ 1)
    (h : ∀ y, U y = T (f y) * g y) :
    P.val M U ≤ P.val L T := by
  let := Fintype.ofFinite X
  refine P.mono_kernel ((hg.pull (L.local_snd M)).mul
    (Layout.pure_eq (L.local_fst M) (hf.comp (L.local_snd M)))) ?_ ?_
  · intro ⟨x,y⟩
    by_cases hxy : x = f y <;> simp [hxy, hi]
  · intro y
    simp [h]

lemma fp_val_le_of_pull {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K}
    {f : Y → X}
    (hf : M.Local L f)
    (h : ∀ y, U y = T (f y)) : P.val M U ≤ P.val L T :=
  fp_val_le_of_pull_mul P hf (M.pure_const 1) (by simp) (by simpa)

lemma fp_val_pull_le {L : Layout S X} {M : Layout S Y} (T : X → K)
    {f : Y → X} (hf : M.Local L f) :
    P.val M (T ∘ f) ≤ P.val L T :=
  fp_val_le_of_pull P hf fun _ => rfl

lemma fp_val_equiv {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K} (e : X ≃ Y)
    (he : L.Local M e) (h : ∀ x, T x = U (e x)) :
    P.val L T = P.val M U :=
  le_antisymm (fp_val_le_of_pull P he h)
    (fp_val_le_of_pull P he.symm fun y => by rw [h, e.apply_symm_apply])

lemma fp_val_comap (L : Layout S X) (T) (e : Y ≃ X) :
    P.val (L.comap e) (T ∘ e) = P.val L T :=
  fp_val_equiv P e (L.local_comap e) (fun _ => rfl)

lemma fp_real_comap (L : Layout S X) (T) (e : Y ≃ X) :
    P.real (L.comap e) (T ∘ e) = P.real L T := by rw [FlexPrice.real, fp_val_comap]; rfl

lemma fp_val_le_of_res (P : FlexPrice S (trivAV K)) {L : Layout S X} {M : Layout S Y}
    {T : X → K} {U : Y → K} (h : L.Res T M U) :
    P.val M U ≤ P.val L T := by
  let := Fintype.ofFinite X
  rw [Layout.res_iff] at h
  obtain ⟨_,hf,h⟩ := h
  exact P.mono_kernel hf (fun _ => trivAV_le_one _) h

end

lemma fp_val_le_of_push [Fintype X] [Finite Y] [DecidableEq Y]
    {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K} {f : X → Y}
    (hf : L.Local M f) (h : ∀ y, U y = ∑ x, if f x = y then T x else 0) :
    P.val M U ≤ P.val L T :=
  P.mono_kernel (Layout.pure_eq (hf.comp (L.local_fst M)) (L.local_snd M))
    (by intro; split <;> simp) (by simp [h])

lemma fp_val_contract_le [Finite X] [Fintype Y]
    (L : Layout S X) (M : Layout S Y) (T : X × Y → K) :
    P.val L (fun x => ∑ y, T (x,y)) ≤ P.val (L.prod M) T := by
  let := Fintype.ofFinite X
  refine fp_val_le_of_push P (L.local_fst M) (fun x => ?_)
  rw [Fintype.sum_prod_type, Finset.sum_comm
    (s := Finset.univ (α := X))]
  simp

lemma fp_val_le_of_pull_contract [Finite X] [Finite Y] [Fintype Z]
    {L : Layout S X} {M : Layout S Y} (N : Layout S Z) {T : X → K} {U : Y → K}
    (f : Y × Z → X) (g : Y × Z → K)
    (hf : (M.prod N).Local L f) (hg : (M.prod N).Pure g) (hi : ∀ i, v (g i) ≤ 1)
    (h : ∀ y, U y = ∑ z, T (f (y,z)) * g (y,z)) :
    P.val M U ≤ P.val L T := by
  rw [funext h]
  exact (fp_val_contract_le P M N (fun i => T (f i) * g i)).trans
    (fp_val_le_of_pull_mul P hf hg hi fun _ => rfl)

section
variable [Finite X]

lemma fp_val_one (L : Layout S X) [Nonempty X] :
    P.val L (fun _ => 1) = 0 := by
  let T : X → K := fun _ => 1
  change P.val L T = 0
  have hT : T ≠ 0 := fun h => one_ne_zero (congrFun h (Classical.arbitrary X))
  have h : P.val (L.prod L) (tmul T T) = P.val L T :=
    le_antisymm
      (fp_val_le_of_pull P (L.local_fst L) fun _ => mul_one _)
      (fp_val_le_of_pull P (L.local_id.prod L.local_id) fun _ => (mul_one _).symm)
  rw [P.val_tmul, fp_val_eq_real P L hT, ← WithBot.coe_add, WithBot.coe_eq_coe] at h
  rw [fp_val_eq_real P L hT, add_eq_left.mp h]
  rfl

lemma fp_val_const (L : Layout S X) (c : K) [Nonempty X] :
    P.val L (fun _ => c) = logBot (v c) := by
  rw [show (fun _ : X => c) = c • fun _ => (1:K) from funext fun _ => (mul_one _).symm,
    P.val_smul, fp_val_one P, add_zero]

lemma fp_entry_le_val (L : Layout S X) (T : X → K) (x : X) :
    logBot (v (T x)) ≤ P.val L T := by
  have : Nonempty X := ⟨x⟩
  rw [← fp_val_const P L]
  exact fp_val_pull_le P T (L.local_const L x)

lemma fp_val_pure_le_zero {L : Layout S X} {T : X → K}
    (hT : L.Pure T) (hi : ∀ x, v (T x) ≤ 1) :
    P.val L T ≤ 0 := by
  rw [← fp_val_one P (.subsingle S Unit)]
  exact fp_val_le_of_pull_mul P (L.local_const _ ()) hT hi (by simp)

lemma fp_val_pure {L : Layout S X} {T : X → K} (hT : L.Pure T)
    (x : X) (hx : ∀ y, v (T y) ≤ v (T x)) :
    P.val L T = logBot (v (T x)) := by
  refine le_antisymm ?_ (fp_entry_le_val P ..)
  have : Nonempty X := ⟨x⟩
  by_cases hz : T x = 0
  · have he : T = 0 := funext fun y =>
      v.eq_zero.mp (le_antisymm (by simpa [hz] using hx y) (v.nonneg _))
    exact (P.val_eq_bot.mpr he).le.trans bot_le
  rw [← fp_val_const P L]
  refine fp_val_le_of_pull_mul P L.local_id ((L.pure_const (T x)⁻¹).mul hT) ?_ ?_
  · intro y
    rw [map_mul, map_inv₀]
    exact (inv_mul_le_iff₀ (v.pos hz)).mpr (by simpa using hx y)
  · intro y
    exact (mul_inv_cancel_left₀ hz _).symm

lemma fp_val_delta [DecidableEq X] (L : Layout S X) (x : X) :
    P.val L (fun y => if y = x then 1 else 0) = 0 := by
  refine (fp_val_pure P (Layout.pure_eq L.local_id (L.local_const L x)) x ?_).trans ?_
  · intro y; by_cases h : y = x <;> simp [h]
  · simp [logBot]

lemma fp_val_atom (a : S) (T : X → K) (x : X)
    (hx : ∀ y, v (T y) ≤ v (T x)) :
    P.val (Layout.atom a X) T = logBot (v (T x)) :=
  fp_val_pure P (Layout.at_atom a T).pure x hx

lemma fp_val_nonneg (P : FlexPrice S (trivAV K)) (L : Layout S X) {T}
    (hT : T ≠ 0) :
    0 ≤ P.val L T := by
  obtain ⟨x,hx⟩ : ∃ x, T x ≠ 0 := Function.ne_iff.mp hT
  apply le_trans _ (fp_entry_le_val P L T x)
  simp [trivAV_eq_one hx, logBot]

lemma fp_real_nonneg (P : FlexPrice S (trivAV K)) (L : Layout S X) (T) :
    0 ≤ P.real L T := by
  rcases eq_or_ne T 0 with rfl | h
  · simp
  exact WithBot.coe_le_coe.mp (show ((0 : ℝ) : WithBot ℝ) ≤ _ from
    (fp_val_nonneg P L h).trans (fp_val_le_real P L T))

end


lemma fp_val_tpi {I : Type} [Fintype I] {A : I → Type} [∀ i, Finite (A i)]
    (L : ∀ i, Layout S (A i)) (T) :
    P.val (Layout.pi L) (tpi T) = ∑ i, P.val (L i) (T i) := by
  rcases isEmpty_or_nonempty I with h | ⟨⟨i⟩⟩
  · rw [Fintype.sum_empty]
    rw [show tpi T = fun _ => 1 from funext (fun x => Fintype.prod_empty _)]
    exact fp_val_one P _
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i,
    ← fp_val_tpi (fun j : {j // j ≠ i} => L j) (fun j => T j),
    ← P.val_tmul]
  refine fp_val_equiv P (Equiv.piSplitAt i A)
    (fun _ _ _ h => ⟨h i, fun j => h j⟩)
    (fun x => Fintype.prod_eq_mul_prod_subtype_ne _ _)
termination_by Fintype.card I
decreasing_by exact Fintype.card_subtype_lt (x := i) (· rfl)

lemma fp_val_tpow [Finite X] (L : Layout S X) (T) (n : ℕ) :
    P.val (L.pow n) (tpow T n) = n • P.val L T := by
  simp [Layout.pow, tpow, fp_val_tpi]


lemma tmul_ne_zero {T : X → K} {U : Y → K} (hT : T ≠ 0) (hU : U ≠ 0) :
    tmul T U ≠ 0 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hT
  obtain ⟨y,hy⟩ := Function.ne_iff.mp hU
  exact Function.ne_iff.mpr ⟨(x,y), mul_ne_zero hx hy⟩

lemma tpi_ne_zero {I : Type} [Fintype I] {X : I → Type} {T : ∀ i, X i → K}
    (h : ∀ i, T i ≠ 0) : tpi T ≠ 0 := by
  choose x hx using fun i => Function.ne_iff.mp (h i)
  exact Function.ne_iff.mpr ⟨x, Finset.prod_ne_zero_iff.mpr (fun i _ => hx i)⟩

lemma tpow_ne_zero {T : X → K} (hT : T ≠ 0) (n : ℕ) : tpow T n ≠ 0 :=
  tpi_ne_zero (fun _ => hT)


variable (P : FlexPrice S v)

lemma fp_real_tmul [Finite X] [Finite Y] (L : Layout S X) (M : Layout S Y)
    {T U} (hT : T ≠ 0) (hU : U ≠ 0) :
    P.real (L.prod M) (tmul T U) = P.real L T + P.real M U := by
  have h := P.val_tmul L M T U
  rwa [fp_val_eq_real P _ (tmul_ne_zero hT hU), fp_val_eq_real P _ hT, fp_val_eq_real P _ hU,
    ← WithBot.coe_add, WithBot.coe_eq_coe] at h

lemma fp_real_tpi {I : Type} [Fintype I] {A : I → Type} [∀ i, Finite (A i)]
    (L : ∀ i, Layout S (A i)) {T : ∀ i, A i → K} (hT : ∀ i, T i ≠ 0) :
    P.real (Layout.pi L) (tpi T) = ∑ i, P.real (L i) (T i) := by
  apply WithBot.coe_eq_coe.mp
  rw [← fp_val_eq_real P _ (tpi_ne_zero hT), fp_val_tpi P, WithBot.coe_sum]
  exact Finset.sum_congr rfl (fun i _ => fp_val_eq_real P _ (hT i))


-- === Price.Sum helpers ===





open scoped Classical

variable {S K X Y I : Type} [Field K] {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}
    [Finite X] [Finite Y] [Fintype I] (P : Price W v)
    {L : Layout S X} {s : Finset S}

lemma pr_direct_tags [DecidableEq Y] (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {M : Layout S Y} (hM : M.supp ⊆ s)
    {f : I → Y} (hf : ∀ a ∈ s, ∀ i j, M.rel a (f i) (f j) → i = j)
    (T : I → X → K) :
    P.val (L.prod M) (∑ i, tmul (T i) (fun y => if y = f i then 1 else 0)) =
      soft (W s) (fun i => P.val L (T i)) := by
  rw [P.direct hs ((L.supp_prod M).trans (Set.union_subset hL hM))]
  · simp [P.val_tmul, fp_val_delta P.toFlexPrice]
  · intro a ha i j x y h hx hy
    simp at hx hy
    apply hf a ha
    rw [← hx.1, ← hy.1]
    exact h.2

lemma pr_val_sum_le_soft (hs : s.Nonempty) (hL : L.supp ⊆ s) (T : I → X → K) :
    P.val L (∑ i, T i) ≤ soft (W s) (fun i => P.val L (T i)) := by
  let M := Layout.shared (Subtype.val : s → S) I
  let f (i : I) : s → I := fun _ => i
  have hM : M.supp ⊆ s :=
    (Layout.supp_pi _).trans (Set.iUnion_subset fun a =>
      (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr a.property))
  rw [← pr_direct_tags P hs hL hM (f := f) (fun a ha i j h => h ⟨a,ha⟩ rfl) T]
  refine (fp_val_contract_le P.toFlexPrice L M _).trans_eq' ?_
  congr 1
  funext x
  simp only [Finset.sum_apply, tmul_apply]
  rw [Finset.sum_comm]
  simp

lemma pr_val_label_soft [DecidableEq X] (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {f : I → X} (hf : ∀ a ∈ s, ∀ i j, L.rel a (f i) (f j) → i = j) :
    P.val L (∑ i, fun x => if x = f i then 1 else 0) =
      soft (W s) (fun _ : I => 0) := by
  rw [P.direct hs hL]
  · simp [fp_val_delta P.toFlexPrice]
  · intro a ha i j x y h hx hy
    simp at hx hy
    apply hf a ha
    rwa [← hx, ← hy]

lemma pr_val_shared_soft [DecidableEq S] [Nonempty I]
    (f : I → S) (X : Type) [Fintype X] :
    P.val (Layout.shared f X) (shared I X K) =
      soft (W (Finset.univ.image f)) (fun _ : X => 0) := by
  let g (x : X) : I → X := fun _ => x
  have hd : shared I X K = ∑ x, fun y => if y = g x then 1 else 0 := by
    funext y
    rw [Finset.sum_apply]
    let i : I := Classical.arbitrary I
    rw [Finset.sum_eq_single (y i)]
    · unfold shared
      have : (∀ i j, y i = y j) ↔ y = g (y i) :=
        ⟨fun h => funext (fun _ => h ..),
         fun h i j => (congrFun h i).trans (congrFun h j).symm⟩
      simp only [this]
    · exact fun x _ hx => ite_eq_right (fun h => hx (congrFun h i).symm)
    · simp
  rw [hd]
  apply pr_val_label_soft P (Finset.univ_nonempty.image f)
  · exact (Layout.supp_pi _).trans (Set.iUnion_subset fun i =>
      (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr (by simp)))
  · intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact fun _ _ h => h i rfl

lemma pr_val_wire_soft [DecidableEq S] (a b : S) (X : Type) [Fintype X] :
    P.val (Layout.wire a b X) (wire X K) =
      soft (W {a,b}) (fun _ : X => 0) := by
  have hd : wire X K = ∑ x, fun y => if y = (x,x) then 1 else 0 := by
    funext ⟨y,z⟩
    simp [wire, ite_and, eq_comm]
  rw [hd]
  apply pr_val_label_soft P (by simp)
  · exact (Layout.supp_prod _ _).trans (Set.union_subset
      ((Layout.supp_atom _ _).trans (by simp))
      ((Layout.supp_atom _ _).trans (by simp)))
  · intro c hc x y h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    exact hc.elim h.1 h.2

lemma pr_val_shared [DecidableEq S] [Nonempty I]
    (f : I → S) (X : Type) [Finite X] [Nonempty X] :
    P.val (Layout.shared f X) (shared I X K) =
      ↑(W (Finset.univ.image f) * Real.log (Nat.card X)) := by
  let := Fintype.ofFinite X
  rw [pr_val_shared_soft P, soft_const, zero_add, Nat.card_eq_fintype_card]

lemma pr_val_wire [DecidableEq S] (a b : S) (X : Type) [Finite X] [Nonempty X] :
    P.val (Layout.wire a b X) (wire X K) =
      ↑(W {a,b} * Real.log (Nat.card X)) := by
  let := Fintype.ofFinite X
  rw [pr_val_wire_soft P, soft_const, zero_add, Nat.card_eq_fintype_card]

lemma pr_val_sum_le (hs : s.Nonempty) (hL : L.supp ⊆ s) {T : I → X → K}
    {b : WithBot ℝ} (h : ∀ i, P.val L (T i) ≤ b) :
    P.val L (∑ i, T i) ≤ b + ↑(W s * Real.log (Fintype.card I)) :=
  (pr_val_sum_le_soft P hs hL T).trans (soft_le_add_log_card (P.width_nonneg _ hs) h)

lemma pr_exists_term [Nonempty I] (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (T : I → X → K) :
    ∃ i, P.val L (∑ j, T j) ≤ P.val L (T i) + ↑(W s * Real.log (Fintype.card I)) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
    (fun j => P.val L (T j)) Finset.univ_nonempty
  exact ⟨i,pr_val_sum_le P hs hL (fun j => hi j (Finset.mem_univ _))⟩

lemma pr_exists_term_real (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {T : I → X → K} (hT : ∑ i, T i ≠ 0) :
    ∃ i, T i ≠ 0 ∧ P.real L (∑ j, T j) ≤ P.real L (T i) + W s * Real.log (Fintype.card I) := by
  have : Nonempty I := not_isEmpty_iff.mp fun _ => hT (by simp)
  obtain ⟨i, hi⟩ := pr_exists_term P hs hL T
  rw [fp_val_eq_real P.toFlexPrice _ hT] at hi
  have hn : T i ≠ 0 := fun h => by simp [h] at hi
  exact ⟨i, hn, by rwa [fp_val_eq_real P.toFlexPrice _ hn, ← WithBot.coe_add, WithBot.coe_le_coe] at hi⟩

lemma pr_val_add_le (hs : s.Nonempty) (hL : L.supp ⊆ s) (T U : X → K) :
    P.val L (T + U) ≤ max (P.val L T) (P.val L U) + ↑(W s * Real.log 2) := by
  simpa [Fin.sum_univ_succ] using
    pr_val_sum_le P hs hL (T := ![T,U]) (b := max (P.val L T) (P.val L U))
      (by intro i; fin_cases i <;> simp)

lemma pr_val_le_of_entry_le (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {T : X → K} {b : WithBot ℝ} (h : ∀ x, logBot (v (T x)) ≤ b) :
    P.val L T ≤ b + ↑(W s * Real.log (Nat.card X)) := by
  let := Fintype.ofFinite X
  let E (x : X) := T x • fun y => if y = x then (1 : K) else 0
  have hsum : T = ∑ x, E x := funext fun y => by simp [E]
  rw [hsum, Nat.card_eq_fintype_card]
  refine pr_val_sum_le P hs hL (fun x => ?_)
  simpa [E, P.val_smul, fp_val_delta P.toFlexPrice] using h x


-- === Layout.exists_split / sum_log_card_leg ===
open Layout (atom)
lemma exists_split {S X : Type} [Finite X] [Nonempty X] (L : Layout S X) (i : S) :
    ∃ (A Y : Type) (_ : Finite A) (_ : Finite Y) (_ : Nonempty A)
      (R : Layout S Y) (e : X ≃ A × Y), Nat.card (L.Leg i) = Nat.card A ∧ i ∉ R.supp ∧
      L = ((atom i A).prod R).comap e := by
  classical
  let R := Layout.pi fun j : {j // j ≠ i} => atom j.val (L.Leg j)
  let e := L.legEquiv.trans (Equiv.piSplitAt i _)
  refine ⟨_, _, inferInstance, ?_, inferInstance, R, e, rfl, ?_, ?_⟩
  · exact Finite.of_surjective (Prod.snd ∘ e) (Prod.snd_surjective.comp e.surjective)
  · rintro ⟨x,y,h⟩
    exact h fun j hij => (j.property hij.symm).elim
  · exact Layout.ext fun s x y =>
      ⟨fun h => by
        by_cases hs : s = i
        · subst s; exact ⟨fun _ => (L.coord_eq_iff ..).mpr h, fun j hij => (j.property hij.symm).elim⟩
        · exact ⟨fun hsi => (hs hsi).elim, fun j hjs => by subst hjs; exact (L.coord_eq_iff ..).mpr h⟩,
       fun h => by
        by_cases hs : s = i
        · subst s; exact (L.coord_eq_iff ..).mp (h.1 rfl)
        · exact (L.coord_eq_iff ..).mp (h.2 ⟨s, hs⟩ rfl)⟩

lemma sum_log_card_leg {S X : Type} [Finite X] (L : Layout S X) :
    ∑ i ∈ L.finite_supp.toFinset, Real.log (Nat.card (L.Leg i)) = Real.log (Nat.card X) := by
  cases isEmpty_or_nonempty X with
  | inl h =>
    have : L.finite_supp.toFinset = ∅ := Finset.eq_empty_of_forall_notMem fun i hi =>
      let ⟨x, _⟩ := L.finite_supp.mem_toFinset.mp hi; isEmptyElim x
    simp [this]
  | inr h =>
    let e := L.legEquivOn L.finite_supp.toFinset (by simp)
    rw [← Finset.sum_attach, Finset.attach_eq_univ, Nat.card_congr e,
      Nat.card_pi, Nat.cast_prod, Real.log_prod]
    · rfl
    intro i _
    exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'


-- === Price.Movement helpers ===
variable {S I K X Y : Type} [Field K] [Finite X] [Finite Y]
  {W : Finset S → ℝ} {v : AbsoluteValue K ℝ} (p : Price W v)

lemma pr_via_wire (L : Layout S Y) (T : X × Y → K) (a b : S) :
    p.val ((atom b X).prod L) T ≤
      p.val ((atom a X).prod L) T + p.val (Layout.wire a b X) (wire X K) := by
  classical
  cases nonempty_fintype X
  rw [← p.val_tmul]
  exact fp_val_le_of_pull_contract p.toFlexPrice (atom a X)
    (fun q => ((q.2,q.1.2),(q.2,q.1.1))) (fun _ => 1)
    (fun _ _ _ h => ⟨⟨h.2,h.1.2⟩,h.2,h.1.1⟩) (Layout.pure_const ..) (by simp)
    (fun _ => by simp [wire])

lemma pr_real_on_comap (L : Layout S X) (e : Y ≃ X) (T : Y → K) :
    p.real (L.comap e) T = p.real L (T ∘ e.symm) := by
  simpa [Function.comp_def] using fp_real_comap p.toFlexPrice L (T ∘ e.symm) e

private lemma log_card_nonneg (X : Type) : 0 ≤ Real.log (Nat.card X) := by
  by_cases h : Nat.card X = 0
  · simp [h]
  exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)

section general

variable [DecidableEq S]

lemma pr_move_leg_left (L : Layout S Y) (T : X × Y → K) (a b : S) :
    |p.real ((atom a X).prod L) T - p.real ((atom b X).prod L) T| ≤
      W {a,b} * Real.log (Nat.card X) := by
  by_cases hT : T = 0
  · rw [hT]
    change |p.toFlexPrice.real _ 0 - p.toFlexPrice.real _ 0| ≤ _
    rw [fp_real_zero p.toFlexPrice, fp_real_zero p.toFlexPrice, sub_self, abs_zero]
    exact mul_nonneg (p.width_nonneg _ (by simp)) (log_card_nonneg _)
  have : Nonempty X := ⟨(Function.ne_iff.mp hT).choose.1⟩
  have h (c d : S) :
      p.real ((atom d X).prod L) T - p.real ((atom c X).prod L) T ≤
      W {c,d} * Real.log (Nat.card X) := by
    rw [sub_le_iff_le_add', ← WithBot.coe_le_coe, WithBot.coe_add, ← fp_val_eq_real p.toFlexPrice _ hT,
      ← fp_val_eq_real p.toFlexPrice _ hT, ← pr_val_wire p]
    exact pr_via_wire p L T c d
  exact abs_sub_le_iff.mpr ⟨by rw [Finset.pair_comm]; exact h .., h ..⟩

lemma pr_move_leg (L : Layout S X) (T : X × Y → K) (a b : S) :
    |p.real (L.prod (atom a Y)) T - p.real (L.prod (atom b Y)) T| ≤
      W {a,b} * Real.log (Nat.card Y) := by
  have h c : L.prod (atom c Y) = ((atom c Y).prod L).comap (Equiv.prodComm ..) :=
    Layout.ext fun _ _ _ => and_comm
  rw [h, pr_real_on_comap p, h, pr_real_on_comap p]
  exact pr_move_leg_left p ..

lemma pr_move_one (L : Layout I X) (T : X → K) (f g : I → S) (i : I)
    (h : ∀ j ≠ i, f j = g j) :
    |p.real (L.map f) T - p.real (L.map g) T| ≤
      W {f i,g i} * Real.log (Nat.card (L.Leg i)) := by
  cases isEmpty_or_nonempty X with
  | inl hX =>
    rw [show T = 0 from funext fun x => isEmptyElim x, fp_real_zero p.toFlexPrice, fp_real_zero p.toFlexPrice, sub_self, abs_zero]
    exact mul_nonneg (p.width_nonneg _ (by simp)) (log_card_nonneg _)
  | inr hX =>
    obtain ⟨A,Y,_,_,_,R,e,hA,hR,hL⟩ := exists_split L i
    rw [hA, hL]
    have hfg : R.map f = R.map g :=
      R.map_congr fun j hj => h j (ne_of_mem_of_not_mem hj hR)
    simp only [Layout.map_comap, Layout.map_prod, Layout.map_atom, pr_real_on_comap p, hfg]
    exact pr_move_leg_left p ..

lemma pr_move_on (L : Layout I X) (T : X → K) (f g : I → S) (s : Finset I)
    (h : ∀ i ∈ L.supp, i ∉ s → f i = g i) :
    |p.real (L.map f) T - p.real (L.map g) T| ≤
      ∑ i ∈ s, W {f i,g i} * Real.log (Nat.card (L.Leg i)) := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty =>
    rw [L.map_congr (fun i hi => h i hi (by simp)), sub_self, abs_zero, Finset.sum_empty]
  | @insert i s hi ih =>
    let k := Function.update f i (g i)
    have ki : k i = g i := Function.update_self ..
    have ko : ∀ j ≠ i, f j = k j := fun _ h => (Function.update_of_ne h ..).symm
    have h' : ∀ j ∈ L.supp, j ∉ s → k j = g j := by
      intro j hj hn
      obtain rfl|hne := eq_or_ne j i
      · exact ki
      rw [← ko _ hne]
      exact h _ hj (by simpa [hne])
    rw [Finset.sum_insert hi]
    refine (abs_sub_le _ (p.real (L.map k) T) _).trans (add_le_add ?_ ?_)
    · rw [← ki]; exact pr_move_one p L T f k i ko
    · exact (ih k h').trans_eq (Finset.sum_congr rfl fun j hj =>
        by rw [← ko _ (ne_of_mem_of_not_mem hj hi)])

lemma pr_move (L : Layout I X) (T : X → K) (f g : I → S) :
    |p.real (L.map f) T - p.real (L.map g) T| ≤
      ∑ i ∈ L.finite_supp.toFinset, W {f i,g i} * Real.log (Nat.card (L.Leg i)) :=
  pr_move_on p L T f g _ fun _ hi hn =>
    (hn (L.finite_supp.mem_toFinset.mpr hi)).elim

lemma pr_move_le (L : Layout I X) (T : X → K) (f g : I → S)
    {d : ℝ} (hd : ∀ i ∈ L.supp, W {f i,g i} ≤ d) :
    |p.real (L.map f) T - p.real (L.map g) T| ≤ d * Real.log (Nat.card X) := by
  rw [← sum_log_card_leg L, Finset.mul_sum]
  exact (pr_move p ..).trans <| Finset.sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_right (hd i (by simpa using hi)) (log_card_nonneg _)

end general


-- === PriceGeometry.Basic helpers ===
def pr_d (_p : Price W v) (a b : S) : ℝ := W {a,b}

lemma pr_d_nonneg (a b : S) : 0 ≤ pr_d p a b :=
  p.width_nonneg _ (by simp)

lemma pr_d_self (a : S) : pr_d p a a = 0 := by
  simp [pr_d,p.width_singleton]

lemma pr_d_comm (a b : S) : pr_d p a b = pr_d p b a := by
  unfold pr_d
  rw [Finset.pair_comm]

lemma pr_real_pair (a b : S) (X : Type) [Finite X] [Nonempty X] :
    p.real ((Layout.atom a X).prod (Layout.atom b X)) (wire X K)
      = pr_d p a b * Real.log (Nat.card X) := by
  exact congrArg (WithBot.unbotD 0) (pr_val_wire p a b X)

lemma pr_d_triangle (a b c : S) : pr_d p a c ≤ pr_d p a b + pr_d p b c := by
  have h := le_of_abs_le (pr_move_leg_left p (Layout.atom c (Fin 2)) (wire _ _) a b)
  rw [pr_real_pair p, pr_real_pair p, ← sub_mul] at h
  exact sub_le_iff_le_add.mp <|
    le_of_mul_le_mul_right h (Real.log_pos (by simp))

variable {T U : Type}

def pr_pull (f : T → S) : Price (fun s => W (s.image f)) v where
  val L t := p.val (L.map f) t
  ultra := p.ultra
  val_eq_bot := p.val_eq_bot
  val_tmul L M t u := by rw [Layout.map_prod, p.val_tmul]
  val_smul L c t := p.val_smul _ c t
  mono_kernel hf := p.mono_kernel (by rw [← Layout.map_prod]; exact hf.map f)
  width_nonneg _ hs := p.width_nonneg _ (hs.image f)
  width_singleton a := by simp [p.width_singleton]
  direct := by
    intro _ _ _ _ s L t hs hL ht
    refine p.direct (hs.image f) ?_ ?_
    · rw [Layout.supp_map, Finset.coe_image]
      exact Set.image_mono hL
    intro b hb i j x y h
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
    exact ht a ha i j x y (h a rfl)


lemma pr_pull_val (f : T → S) [Finite X] (L : Layout T X) (t : X → K) :
    (pr_pull p f).val L t = p.val (L.map f) t := rfl

lemma pr_pull_d (f : T → S) (a b : T) :
    pr_d (pr_pull p f) a b = pr_d p (f a) (f b) := by
  simp [pr_d]

variable {p}
variable {W' : Finset T → ℝ} {W'' : Finset U → ℝ}
variable {q : Price W' v} {r : Price W'' v}
variable {f : S → T} {g : T → U}


lemma scale_soft {I : Type*} [Fintype I] {r : ℝ} (hr : 0 < r) (w : ℝ)
    (c : I → WithBot ℝ) :
    scaleBot r (soft w c) = soft (r*w) (fun i => scaleBot r (c i)) := by
  by_cases hw : w = 0
  · subst w
    rw [mul_zero, soft_zero, soft_zero]
    exact Finset.apply_sup_eq_sup_comp_of_linearOrder _ (scaleBot_mono hr.le) rfl
  simp only [soft, ite_eq_right hw, ite_eq_right (mul_ne_zero hr.ne' hw), scaleBot_scaleBot]
  rw [show (r*w)⁻¹*r = w⁻¹ by field_simp]

private lemma powUltra (p : Price W v) {r : ℝ} (hr : 0 < r) :
    IsNonarchimedean (fun x => v x ^ r) := by
  intro x y
  rcases le_max_iff.mp (p.ultra x y) with h|h
  · exact le_max_of_le_left (Real.rpow_le_rpow (v.nonneg _) h hr.le)
  · exact le_max_of_le_right (Real.rpow_le_rpow (v.nonneg _) h hr.le)

-- Compare OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Envelope.Score (rpow pattern).
lemma exists_powAV (p : Price W v) {r : ℝ} (hr : 0 < r) :
    ∃ v' : AbsoluteValue K ℝ, ∀ x, v' x = v x ^ r :=
  ⟨{
    toFun x := v x ^ r
    map_mul' x y := by rw [map_mul, Real.mul_rpow (v.nonneg _) (v.nonneg _)]
    nonneg' x := Real.rpow_nonneg (v.nonneg x) _
    eq_zero' x := by simp [Real.rpow_eq_zero_iff_of_nonneg (v.nonneg _), hr.ne'], add_le' x y := (powUltra p hr).add_le (fun _ => Real.rpow_nonneg (v.nonneg _) _)
  },fun _ => rfl⟩

def pr_scalePow (p : Price W v) {r : ℝ} (hr : 0 < r) {v' : AbsoluteValue K ℝ}
    (hv : ∀ x, v' x = v x ^ r) : Price (r • W) v' where
  val L t := scaleBot r (p.val L t)
  ultra x y := by rw [hv,hv,hv]; exact powUltra p hr x y
  val_eq_bot := scaleBot_eq_bot.trans p.val_eq_bot
  val_tmul _ _ _ _ := by rw [p.val_tmul, scaleBot_add]
  val_smul L c t := by
    rw [p.val_smul, scaleBot_add]
    congr 1
    rcases eq_or_ne c 0 with rfl|hc
    · simp
    simp [logBot,hc]
    rw [scaleBot_coe,hv,Real.log_rpow (v.pos hc)]
  mono_kernel hf hi h := scaleBot_mono hr.le (p.mono_kernel hf (by
    intro i
    apply (Real.rpow_le_rpow_iff (v.nonneg _) zero_le_one hr).mp
    rw [Real.one_rpow, ← hv]
    exact hi _) h)

  width_nonneg _ hs := mul_nonneg hr.le (p.width_nonneg _ hs)
  width_singleton a := by simp [p.width_singleton]
  direct hs hL ht := by rw [p.direct hs hL ht, scale_soft hr]; rfl

def pr_scale_triv (p : Price W (trivAV K)) {r : ℝ} (hr : 0 < r) :
    Price (r • W) (trivAV K) :=
  pr_scalePow p hr (by intro x; rw [trivAV_apply]; split <;> simp [hr.ne'])

lemma scale_triv_val (p : Price W (trivAV K)) {r : ℝ} (hr : 0 < r)
    [Finite X] (L : Layout S X) (t : X → K) :
    (pr_scale_triv p hr).val L t = scaleBot r (p.val L t) := rfl


end Conjectures.Bsd.SgCapacityScreenV1.P
