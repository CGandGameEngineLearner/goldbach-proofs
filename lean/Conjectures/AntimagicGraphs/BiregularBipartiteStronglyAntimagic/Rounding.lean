import Conjectures.AntimagicGraphs.BiregularBipartiteStronglyAntimagic.Incidence

/-! Fiber-preserving matchings and cutting a permutation at unmatched ends. -/
namespace BAM.OddCase
open Finset
variable {I K Y : Type} [Fintype I] [Fintype K] [Fintype Y]
    [DecidableEq I] [DecidableEq Y]

def fiber (p : I → Y) (y : Y) : Finset I := univ.filter fun i => p i = y

theorem mem_fiber {p : I → Y} {y : Y} {i : I} : i ∈ fiber p y ↔ p i = y := by
  simp [fiber]

theorem fiber_all (p : I → Y) : ∑ y, (fiber p y).card = Fintype.card I := by
  simpa [fiber] using sum_card_fiberwise_eq_card_filter univ univ p

theorem fiber_equiv {p : I → Y} {q : K → Y}
    (h : ∀ y, (fiber p y).card = (fiber q y).card) :
    ∃ a : I ≃ K, ∀ i, q (a i) = p i := by
  have hc : ∀ y, Fintype.card {i // p i = y} = Fintype.card {i // q i = y} := by
    intro y
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact h y
  let a := fun y => Fintype.equivOfCardEq (hc y)
  refine ⟨(Equiv.sigmaFiberEquiv p).symm.trans
    ((Equiv.sigmaCongrRight a).trans (Equiv.sigmaFiberEquiv q)), ?_⟩
  exact fun i => (a (p i) ⟨i,rfl⟩).property

def keep (p : I → Y) (J : Finset I) (y : Y) : Finset I :=
  (fiber p y).filter (fun i => i ∉ J)

def ends (p : I → Y) (J : Finset I) (y : Y) : Finset I :=
  (fiber p y).filter (fun i => i ∈ J)

theorem card_keep (p : I → Y) (J : Finset I) (y : Y) :
    (ends p J y).card + (keep p J y).card = (fiber p y).card :=
  card_filter_add_card_filter_not _

theorem sum_ends (p : I → Y) (J : Finset I) : ∑ y, (ends p J y).card = J.card := by
  have he : ∀ y, ends p J y = J.filter (fun i => p i = y) := by
    intro y
    ext i
    simp [ends, fiber, and_comm]
  simp_rw [he]
  simpa using sum_card_fiberwise_eq_card_filter J univ p

theorem cut_count (p : I → Y) (m : Y → ℕ) (hm : ∀ y, m y ≤ (fiber p y).card) :
    ∃ J : Finset I, (∀ y, (keep p J y).card = m y) ∧ J.card + ∑ y, m y = Fintype.card I := by
  choose T hT hc using fun y => exists_subset_card_eq (hm y)
  let J := univ.filter fun i => i ∉ T (p i)
  have hk : ∀ y, (keep p J y).card = m y := by
    intro y
    rw [← hc]
    congr 1
    ext i
    simp only [keep, J, mem_filter, mem_univ, true_and, not_not, mem_fiber]
    exact ⟨fun ⟨e,h⟩ => e ▸ h, fun h => by
      have e := mem_fiber.mp (hT y h)
      exact ⟨e, by rwa [e]⟩⟩
  refine ⟨J,hk,?_⟩
  rw [← sum_ends p J, ← sum_add_distrib, ← fiber_all p]
  exact sum_congr rfl fun y _ => by rw [← hk, card_keep]

def port (p : I → Y) (J : Finset I) (i : I) : Option Y :=
  if i ∈ J then none else some (p i)

theorem port_some (p : I → Y) (J : Finset I) (y : Y) :
    fiber (port p J) (some y) = keep p J y := by
  ext i
  by_cases h : i ∈ J <;> simp [fiber, port, keep, h]

theorem port_none (p : I → Y) (J : Finset I) : fiber (port p J) none = J := by
  ext i
  by_cases h : i ∈ J <;> simp [fiber, port, h]

theorem cut_perm (p q : I → Y) (m : Y → ℕ)
    (hp : ∀ y, m y ≤ (fiber p y).card) (hq : ∀ y, m y ≤ (fiber q y).card) :
    ∃ (J K : Finset I) (σ : Equiv.Perm I),
      (∀ y, (keep p J y).card = m y) ∧ (∀ y, (keep q K y).card = m y) ∧
      J.card + ∑ y, m y = Fintype.card I ∧
      (∀ i, σ i ∈ J ↔ i ∈ K) ∧ ∀ i, i ∉ K → p (σ i) = q i := by
  obtain ⟨J,hJ,hj⟩ := cut_count p m hp
  obtain ⟨K,hK,hk⟩ := cut_count q m hq
  have he : ∀ u, (fiber (port q K) u).card = (fiber (port p J) u).card := by
    rintro (_|y)
    · rw [port_none, port_none]; omega
    · rw [port_some, port_some, hK, hJ]
  obtain ⟨σ, hσ⟩ := fiber_equiv he
  have hd : ∀ i, σ i ∈ J ↔ i ∈ K := by
    intro i
    have e := hσ i
    by_cases h : σ i ∈ J <;> by_cases g : i ∈ K <;> simp_all only [port, h, g,
      ite_true, ite_false, not_true_eq_false, Option.some_ne_none,
      reduceCtorEq, iff_self, not_false_eq_true]
  refine ⟨J,K,σ,hJ,hK,hj,hd,?_⟩
  intro i hi
  have hi' := mt (hd i).mp hi
  simpa [port, hi, hi'] using hσ i

end BAM.OddCase

/-!
Rounding indivisible assignments with lower and upper quotas by two applications
of Hall's theorem. The two matchings are combined by a fixed point argument.
-/
namespace BAM.OddRound
open Finset

lemma join_matchings {E T S : Type} {R : E → T → Prop}
    (f : E → T) (hf : Function.Injective f) (hR : ∀ e, R e (f e))
    (g : S → E) (hg : Function.Injective g)
    (m : S → T) (hm : Function.Injective m) (hS : ∀ s, R (g s) (m s)) :
    ∃ F : E → T, Function.Injective F ∧ (∀ e, R e (F e)) ∧
      ∀ s, ∃ e, F e = m s := by
  classical
  let op : Set E →o Set E :=
    { toFun := fun A => {e | ∀ s, g s = e → ∃ d ∈ A, f d = m s}
      monotone' := by
        intro A B h e he s hs
        obtain ⟨d, hd, heq⟩ := he s hs
        exact ⟨d, h hd, heq⟩ }
  let A := op.lfp
  have hA : ∀ e, e ∈ A ↔ ∀ s, g s = e → ∃ d ∈ A, f d = m s := by
    intro e
    change e ∈ A ↔ e ∈ op A
    rw [show op A = A from op.map_lfp]
  have hOut : ∀ e ∉ A, ∃ s, g s = e ∧ ∀ d ∈ A, f d ≠ m s := by
    intro e he
    rw [hA] at he
    push Not at he
    exact he
  choose k hk hk' using hOut
  let F := fun e => if h : e ∈ A then f e else m (k e h)
  refine ⟨F, ?_, ?_, ?_⟩
  · intro e e' h
    unfold F at h
    split at h <;> rename_i he <;> split at h <;> rename_i he'
    · exact hf h
    · exact (hk' e' he' e he h).elim
    · exact (hk' e he e' he' h.symm).elim
    · exact (hk e he).symm.trans ((congrArg g (hm h)).trans (hk e' he'))
  · intro e
    unfold F
    split
    · exact hR e
    · rename_i he
      have hh := hS (k e he)
      rw [hk e he] at hh
      exact hh
  · intro s
    by_cases h : g s ∈ A
    · obtain ⟨d, hd, hdm⟩ := (hA _).mp h s rfl
      exact ⟨d, by simp [F, hd, hdm]⟩
    · refine ⟨g s, ?_⟩
      dsimp only [F]
      rw [dite_eq_right h, hg (hk (g s) h)]

variable {E I : Type} [Fintype E] [Fintype I]

def slots (b : I → ℕ) (U : Finset I) : Finset (Σ i, Fin (b i)) :=
  U.sigma (fun _ => univ)

omit [Fintype I] in
lemma slots_mem (b : I → ℕ) (U : Finset I) (s : Σ i, Fin (b i)) :
    s ∈ slots b U ↔ s.1 ∈ U := by
  simp [slots]

omit [Fintype I] in
lemma slots_card (b : I → ℕ) (U : Finset I) :
    (slots b U).card = ∑ i ∈ U, b i := by
  simp [slots, card_sigma]

lemma upper_matching (D : ℕ) (hD : 0 < D) (w : E → I → ℕ) (cap : I → ℕ)
    (hw : ∀ e, ∑ i, w e i = D) (hc : ∀ i, ∑ e, w e i ≤ D * cap i) :
    ∃ f : E → (Σ i, Fin (cap i)), Function.Injective f ∧ ∀ e, 0 < w e (f e).1 := by
  classical
  let N := fun e => univ.filter (fun s : Σ i, Fin (cap i) => 0 < w e s.1)
  have hall : ∀ K : Finset E, K.card ≤ (K.biUnion N).card := by
    intro K
    let U := univ.filter (fun i => ∃ e ∈ K, 0 < w e i)
    have hsub : slots cap U ⊆ K.biUnion N := by
      intro s hs
      obtain ⟨e, he, hw'⟩ := (mem_filter.mp ((slots_mem _ _ _).mp hs)).2
      exact mem_biUnion.mpr ⟨e, he, mem_filter.mpr ⟨mem_univ _, hw'⟩⟩
    refine le_trans ?_ (card_le_card hsub)
    rw [slots_card]
    apply Nat.le_of_mul_le_mul_left _ hD
    calc
      D * K.card = ∑ e ∈ K, ∑ i ∈ U, w e i := by
        have hu : ∀ e ∈ K, (∑ i ∈ U, w e i) = D := by
          intro e he
          rw [← hw e]
          apply sum_subset (subset_univ _)
          intro i _ hi
          exact Nat.eq_zero_of_not_pos fun hp => hi
            (mem_filter.mpr ⟨mem_univ _, e, he, hp⟩)
        rw [sum_congr rfl hu, sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ D * ∑ i ∈ U, cap i := by
        rw [sum_comm, mul_sum]
        refine sum_le_sum (fun i _ => le_trans ?_ (hc i))
        exact sum_le_sum_of_subset (subset_univ _)
  obtain ⟨f, hf, h⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  exact ⟨f, hf, fun e => (mem_filter.mp (h e)).2⟩

lemma lower_matching (D : ℕ) (hD : 0 < D) (w : E → I → ℕ) (low : I → ℕ)
    (hw : ∀ e, ∑ i, w e i = D) (hl : ∀ i, D * low i ≤ ∑ e, w e i) :
    ∃ g : (Σ i, Fin (low i)) → E, Function.Injective g ∧ ∀ s, 0 < w (g s) s.1 := by
  classical
  let N := fun s : Σ i, Fin (low i) => univ.filter (fun e => 0 < w e s.1)
  have hall : ∀ K : Finset (Σ i, Fin (low i)), K.card ≤ (K.biUnion N).card := by
    intro K
    let U := K.image Sigma.fst
    have hsub : K ⊆ slots low U := fun s hs => (slots_mem _ _ _).mpr (mem_image_of_mem _ hs)
    refine le_trans (card_le_card hsub) ?_
    rw [slots_card]
    apply Nat.le_of_mul_le_mul_left _ hD
    calc
      D * ∑ i ∈ U, low i ≤ ∑ i ∈ U, ∑ e ∈ K.biUnion N, w e i := by
        rw [mul_sum]
        apply sum_le_sum
        intro i hi
        obtain ⟨s, hs, rfl⟩ := mem_image.mp hi
        apply (hl s.1).trans
        apply le_of_eq
        symm
        apply sum_subset (subset_univ _)
        intro e _ he
        exact Nat.eq_zero_of_not_pos fun hp => he
          (mem_biUnion.mpr ⟨s, hs, mem_filter.mpr ⟨mem_univ _, hp⟩⟩)
      _ ≤ D * (K.biUnion N).card := by
        rw [sum_comm, Nat.mul_comm, ← smul_eq_mul, ← sum_const]
        refine sum_le_sum (fun e _ => ?_)
        rw [← hw e]
        exact sum_le_sum_of_subset (subset_univ _)
  obtain ⟨g, hg, h⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  exact ⟨g, hg, fun s => (mem_filter.mp (h s)).2⟩


variable [DecidableEq I]

lemma allocate (D : ℕ) (hD : 0 < D) (w : E → I → ℕ) (hw : ∀ e, ∑ i, w e i = D) :
    ∃ F : E → I, (∀ e, 0 < w e (F e)) ∧
      ∀ i, let n := (univ.filter (fun e => F e = i)).card
           let u := ∑ e, w e i
           D * n ≤ u + (D - 1) ∧ u ≤ D * n + (D - 1) := by
  classical
  let u := fun i => ∑ e, w e i
  let lo := fun i => u i / D
  let hi := fun i => (u i + (D - 1)) / D
  have hl : ∀ i, D * lo i ≤ u i := fun i => Nat.mul_div_le (u i) D
  have hh : ∀ i, u i ≤ D * hi i := by
    intro i
    unfold hi
    have := Nat.div_add_mod (u i + (D - 1)) D
    have := Nat.mod_lt (u i + (D - 1)) hD
    omega
  have hle : ∀ i, lo i ≤ hi i := fun i =>
    Nat.le_of_mul_le_mul_left ((hl i).trans (hh i)) hD
  obtain ⟨f, hf, hfw⟩ := upper_matching D hD w hi hw hh
  obtain ⟨g, hg, hgw⟩ := lower_matching D hD w lo hw hl
  let m : (Σ i, Fin (lo i)) → (Σ i, Fin (hi i)) :=
    fun s => ⟨s.1, Fin.castLE (hle s.1) s.2⟩
  have hm : Function.Injective m := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    have e : i = j := congrArg Sigma.fst h
    subst j
    have h' : a.val = b.val := congrArg (fun t => t.snd.val) h
    rw [Fin.ext h']
  obtain ⟨F, hF, hFw, hcover⟩ := join_matchings (R := fun e s => 0 < w e s.1)
    f hf hfw g hg m hm hgw
  refine ⟨fun e => (F e).1, hFw, ?_⟩
  intro i
  let S := univ.filter (fun e => (F e).1 = i)
  have hu : (S.image F) ⊆ slots hi {i} := by
    intro s hs
    obtain ⟨e, he, rfl⟩ := mem_image.mp hs
    exact (slots_mem _ _ _).mpr (mem_singleton.mpr (mem_filter.mp he).2)
  have hd : ((slots lo {i}).image m) ⊆ S.image F := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := mem_image.mp ht
    obtain ⟨e, he⟩ := hcover s
    refine mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, ?_⟩, he⟩
    rw [he]
    exact mem_singleton.mp ((slots_mem lo {i} s).mp hs)
  have hu' := card_le_card hu
  have hd' := card_le_card hd
  rw [card_image_of_injective _ hF, slots_card, sum_singleton] at hu'
  rw [card_image_of_injective _ hm, slots_card, sum_singleton, card_image_of_injective _ hF] at hd'
  change D * S.card ≤ u i + (D - 1) ∧ u i ≤ D * S.card + (D - 1)
  have hb := Nat.mul_le_mul_left D hu'
  have he := Nat.mul_le_mul_left D hd'
  have h₁ : D * S.card ≤ u i + (D - 1) :=
    hb.trans (Nat.mul_div_le _ D)
  have h₂ := Nat.div_add_mod (u i) D
  have h₃ := Nat.mod_lt (u i) hD
  unfold lo at he
  exact ⟨h₁, by omega⟩

end BAM.OddRound

namespace BAM.OddRound

open Finset

variable {X Y E : Type} [Fintype X] [Fintype Y] [Fintype E]
    [DecidableEq X] [DecidableEq Y]

/-- Round edge weights while keeping the specified left degrees and
rounding each right degree up or down. -/
theorem choose_edges (L : E → X) (R : E → Y) (D k : ℕ) (hD : 0 < D)
    (u : E → ℕ) (hu : ∀ e, u e ≤ D)
    (hL : ∀ x, ∑ e with L e = x, u e = D*k) :
    ∃ F : Finset E, (∀ e ∈ F, 0 < u e) ∧
      (∀ x, (F.filter fun e => L e = x).card = k) ∧
      ∀ y, let a := (F.filter fun e => R e = y).card
           let b := ∑ e with R e = y, u e
           D*a < b+D ∧ b < D*a+D := by
  classical
  let w : E → X ⊕ Y → ℕ := fun e j =>
    match j with
    | .inl x => if L e = x then u e else 0
    | .inr y => if R e = y then D - u e else 0
  have hw (e : E) : ∑ j, w e j = D := by
    rw [Fintype.sum_sum_type]
    simp [w, Nat.add_sub_of_le (hu e)]
  obtain ⟨r, hr, hb⟩ := allocate D hD w hw
  let F := univ.filter (fun e => r e = Sum.inl (L e))
  have hdom (e : E) : r e = Sum.inl (L e) ∨ r e = Sum.inr (R e) := by
    have h := hr e
    cases he : r e with
    | inl x =>
      rw [he] at h
      by_cases hx : L e = x
      · simp [hx]
      · simp [w, hx] at h
    | inr y =>
      rw [he] at h
      by_cases hy : R e = y
      · simp [hy]
      · simp [w, hy] at h
  refine ⟨F, ?_, ?_, ?_⟩
  · intro e he
    have h := hr e
    rw [(mem_filter.mp he).2] at h
    simpa [w] using h
  · intro x
    have he : (univ.filter fun e => r e = Sum.inl x) = F.filter fun e => L e = x := by
      ext e
      rcases hdom e with h | h <;> simp [F, h]
    have hu' : ∑ e, w e (Sum.inl x) = D*k := by
      rw [← hL, sum_filter]
    have h := hb (Sum.inl x)
    dsimp only at h
    rw [he, hu'] at h
    let a := (F.filter fun e => L e = x).card
    change D*a ≤ D*k + (D-1) ∧ D*k ≤ D*a + (D-1) at h
    change a = k
    rcases lt_trichotomy a k with ha|ha|ha
    · have := Nat.mul_le_mul_left D ha
      rw [Nat.mul_succ] at this
      omega
    · exact ha
    · have := Nat.mul_le_mul_left D ha
      rw [Nat.mul_succ] at this
      omega
  · intro y
    have hc : (univ.filter fun e => r e = Sum.inr y).card +
        (F.filter fun e => R e = y).card = (univ.filter fun e => R e = y).card := by
      rw [card_filter, show F.filter (fun e => R e = y) =
        univ.filter (fun e => r e = Sum.inl (L e) ∧ R e = y) from filter_filter _ _ _,
        card_filter, card_filter, ← sum_add_distrib]
      apply sum_congr rfl
      intro e _
      rcases hdom e with h | h <;> simp [h]
    have hw' : (∑ e, w e (Sum.inr y)) + (∑ e with R e = y, u e) =
        D * (univ.filter fun e => R e = y).card := by
      rw [show (∑ e, w e (Sum.inr y)) = ∑ e with R e = y, (D - u e) from
        (sum_filter _ _).symm, ← sum_add_distrib]
      simp only [Nat.sub_add_cancel (hu _), sum_const, smul_eq_mul, mul_comm D]
    have h := hb (Sum.inr y)
    dsimp only at h ⊢
    have he := congrArg (D * ·) hc
    rw [Nat.mul_add] at he
    omega

end BAM.OddRound

/-! Reserve one edge at each low-degree vertex, then orient the remaining
pairs by rounding a second incidence assignment. -/
namespace BAM.OddCase
open Finset
variable {X Y E I : Type} [Fintype X] [Fintype Y] [Fintype E] [Fintype I]
    [DecidableEq X] [DecidableEq Y] [DecidableEq E] {s t q : ℕ}

theorem card_on (F : Finset E) (p : E → Y) (y : Y) :
    (F.filter (fun e => p e = y)).card = ((fiber p y).filter (· ∈ F)).card := by
  congr 1
  ext i
  simp only [mem_filter, mem_fiber, and_comm]

theorem count_rest (F : Finset E) (p : E → Y) (y : Y) :
    (∑ e with p e = y, if e ∈ F then 0 else 1) + (F.filter (fun e => p e = y)).card =
    (univ.filter (fun e => p e = y)).card := by
  rw [card_on, card_filter]
  change (∑ e ∈ fiber p y, _) + _ = (fiber p y).card
  rw [← sum_add_distrib]
  simp [ite_add_ite]

theorem count_parts {F U : Finset E} (h : ∀ e ∈ U, e ∉ F)
    (p : E → Y) (y : Y) :
    (F.filter (fun e => p e = y)).card + (U.filter (fun e => p e = y)).card +
    ((univ.filter (fun e => e ∉ F ∧ e ∉ U)).filter (fun e => p e = y)).card =
    (univ.filter (fun e => p e = y)).card := by
  rw [card_on, card_on U, card_on (univ.filter _), card_filter, card_filter, card_filter,
    ← sum_add_distrib, ← sum_add_distrib]
  change _ = (fiber p y).card
  suffices h1 : ∀ e : E, (if e ∈ F then 1 else 0) + (if e ∈ U then 1 else 0) +
      (if e ∈ univ.filter (fun e => e ∉ F ∧ e ∉ U) then 1 else 0) = (1 : ℕ) by
    simp only [h1, sum_const, smul_eq_mul, mul_one]
  intro e
  by_cases hu : e ∈ U
  · simp [hu, h e hu]
  · by_cases hf : e ∈ F <;> simp [hu,hf]

structure Split (B : Board X Y E s t) (q : ℕ) (F U V : Finset E) : Prop where
  disj : ∀ e ∈ U, e ∉ F
  rest : V = univ.filter (fun e => e ∉ F ∧ e ∉ U)
  low : ∀ x, (F.filter (fun e => B.L e = x)).card = 1
  tail : ∀ x, (U.filter (fun e => B.L e = x)).card = q
  head : ∀ x, (V.filter (fun e => B.L e = x)).card = q
  high : ∀ y, let h := (F.filter (fun e => B.R e = y)).card
    1 ≤ h ∧ (t = s + 1 → h ≤ 2)
  bal : ∀ y, let h := (F.filter (fun e => B.R e = y)).card
             let u := (U.filter (fun e => B.R e = y)).card
             let v := (V.filter (fun e => B.R e = y)).card
             h + u + v = t ∧ u ≤ v + 1 ∧ v ≤ u + 1

theorem split_exists (B : Board X Y E s t) (hs : s = 2*q+1) (ht : s < t) :
    ∃ F U V : Finset E, Split B q F U V := by
  have h₁ : ∀ x, (∑ e with B.L e = x, (1 : ℕ)) = s * 1 := by
    intro x
    simp [B.left_deg]
  obtain ⟨F, _, hf, hy⟩ :=
    OddRound.choose_edges B.L B.R s 1 (by omega) (fun _ => 1) (by intro; omega) h₁
  let w := fun e : E => if e ∈ F then 0 else 1
  have h₂ : ∀ x, (∑ e with B.L e = x, w e) = 2*q := by
    intro x
    have h := count_rest F B.L x
    rw [hf, B.left_deg] at h
    unfold w
    omega
  obtain ⟨U, hu, hx, hz⟩ := OddRound.choose_edges B.L B.R 2 q (by decide) w
    (by intro e; unfold w; split <;> decide) h₂
  have hd : ∀ e ∈ U, e ∉ F := by
    intro e he he'
    have h := hu e he
    simp [w,he'] at h
  refine ⟨F,U,_,hd,rfl,hf,hx,?_,?_,?_⟩
  · intro x
    have h := count_parts hd B.L x
    rw [hf, hx, B.left_deg] at h
    omega
  · intro y
    have h := hy y
    simp only [sum_const, smul_eq_mul, mul_one, B.right_deg] at h
    dsimp only
    let a := (F.filter (fun e => B.R e = y)).card
    change s*a < t+s ∧ t < s*a+s at h
    change 1 ≤ a ∧ _
    constructor
    · by_contra! ha
      rw [show a = 0 by omega, Nat.mul_zero] at h
      omega
    · intro he
      change a ≤ 2
      by_contra! ha
      have hm := Nat.mul_le_mul_left s (show 3 ≤ a by omega)
      omega
  · intro y
    have h := count_parts hd B.R y
    rw [B.right_deg] at h
    have h' := count_rest F B.R y
    rw [B.right_deg] at h'
    have hz' := hz y
    dsimp only [w] at hz'
    dsimp only
    omega

end BAM.OddCase

/-! Reindex the board by a reserved edge at each low vertex and two
copies of a common index set for the paired edges. -/
namespace BAM.OddCase
open Finset
variable {X Y E I : Type} [Fintype X] [Fintype Y] [Fintype E] [Fintype I]
    [DecidableEq X] [DecidableEq Y] [DecidableEq E] {s t q : ℕ}

omit [Fintype Y] [Fintype E] [DecidableEq E] in
theorem equiv_count (F : Finset E) (a : I ≃ ↥F) (p : E → Y) (y : Y) :
    (fiber (fun i => p (a i)) y).card = (F.filter (fun e => p e = y)).card := by
  rw [fiber, card_filter, card_filter, ← sum_coe_sort F, ← Equiv.sum_comp a]

omit [Fintype Y] [Fintype E] [DecidableEq E] in
theorem sub_count (F : Finset E) (p : E → Y) (y : Y) :
    (fiber (fun i : ↥F => p i) y).card = (F.filter (fun e => p e = y)).card :=
  equiv_count F (Equiv.refl _) p y

omit [DecidableEq X] in
theorem join_three (F U V : Finset E) (a : X ≃ ↥F) (c : ↥U ≃ ↥V)
    (hV : V = univ.filter (fun i => i ∉ F ∧ i ∉ U))
    (hc : Fintype.card X + (Fintype.card ↥U + Fintype.card ↥U) = Fintype.card E) :
    ∃ e : (X ⊕ (↥U ⊕ ↥U)) ≃ E, (∀ x, e (.inl x) = a x) ∧
      (∀ i, e (.inr (.inl i)) = i) ∧ (∀ i, e (.inr (.inr i)) = c i) := by
  let f : X ⊕ (↥U ⊕ ↥U) → E :=
    Sum.elim (fun x => a x) (Sum.elim Subtype.val (fun i => c i))
  have hf : Function.Surjective f := by
    intro j
    by_cases h : j ∈ F
    · obtain ⟨x,hx⟩ := a.surjective ⟨j,h⟩
      exact ⟨.inl x, congrArg Subtype.val hx⟩
    by_cases hu : j ∈ U
    · exact ⟨.inr (.inl ⟨j,hu⟩),rfl⟩
    have hv : j ∈ V := by rw [hV]; exact mem_filter.mpr ⟨mem_univ _,h,hu⟩
    obtain ⟨i,hi⟩ := c.surjective ⟨j,hv⟩
    exact ⟨.inr (.inr i), congrArg Subtype.val hi⟩
  have hb := (Fintype.bijective_iff_surjective_and_card f).mpr
    ⟨hf, by rw [Fintype.card_sum, Fintype.card_sum]; exact hc⟩
  exact ⟨Equiv.ofBijective f hb, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

structure Frame (B : Board X Y E s t) (q : ℕ) (I : Type) [Fintype I] where
  e : (X ⊕ (I ⊕ I)) ≃ E
  x : I → X
  z : X → Y
  u : I → Y
  v : I → Y
  left0 : ∀ j, B.L (e (.inl j)) = j
  left1 : ∀ i, B.L (e (.inr (.inl i))) = x i
  left2 : ∀ i, B.L (e (.inr (.inr i))) = x i
  right0 : ∀ j, B.R (e (.inl j)) = z j
  right1 : ∀ i, B.R (e (.inr (.inl i))) = u i
  right2 : ∀ i, B.R (e (.inr (.inr i))) = v i
  left : ∀ j, (fiber x j).card = q
  high : ∀ y, let h := (fiber z y).card
    1 ≤ h ∧ (t = s + 1 → h ≤ 2)
  bal : ∀ y, let h := (fiber z y).card
             let d := (fiber u y).card
             let k := (fiber v y).card
             h + d + k = t ∧ d ≤ k + 1 ∧ k ≤ d + 1

theorem frame_exists (B : Board X Y E s t) (hs : s = 2*q+1) (ht : s < t) :
    ∃ U : Finset E, Nonempty (Frame B q ↥U) := by
  obtain ⟨F,U,V,H⟩ := split_exists B hs ht
  have hf : ∀ j, (fiber id j).card = (fiber (fun i : ↥F => B.L i) j).card := by
    intro j
    rw [sub_count, H.low]
    simp [fiber, card_filter]
  obtain ⟨a,ha⟩ := fiber_equiv hf
  have hu : ∀ j, (fiber (fun i : ↥U => B.L i) j).card = (fiber (fun i : ↥V => B.L i) j).card :=
    fun j => by rw [sub_count, sub_count, H.tail, H.head]
  obtain ⟨c,hc⟩ := fiber_equiv hu
  have hx : ∀ j, (fiber (fun i : ↥U => B.L i) j).card = q := by
    intro j; rw [sub_count, H.tail]
  have hn := fiber_all (fun i : ↥U => B.L i)
  simp only [hx, sum_const, card_univ, smul_eq_mul] at hn
  obtain ⟨e,he,he',he''⟩ := join_three F U V a c H.rest (by
    rw [← hn, B.card_left, hs]
    ring)
  refine ⟨U,⟨⟨e, (fun i => B.L i), (fun j => B.R (a j)), (fun i => B.R i),
    (fun i => B.R (c i)), ?_, ?_, ?_, ?_, ?_, ?_, hx, ?_, ?_⟩⟩⟩
  · intro j; rw [he]; exact ha j
  · intro i; rw [he']
  · intro i; rw [he'']; exact hc i
  · intro j; rw [he]
  · intro i; rw [he']
  · intro i; rw [he'']
  · intro y
    dsimp only
    rw [equiv_count F a]
    exact H.high y
  · intro y
    dsimp only
    rw [equiv_count F a, sub_count, equiv_count V c]
    exact H.bal y

namespace Frame
omit [DecidableEq E] [Fintype Y]
variable {B : Board X Y E s t} (A : Frame B q I)
include A in
theorem size : Fintype.card I = q * Fintype.card X := by
  classical
  rw [← fiber_all A.x]
  simp only [A.left, sum_const, card_univ, smul_eq_mul, Nat.mul_comm]

theorem hits (y : Y) :
    (fiber A.z y).card + (fiber A.u y).card + (fiber A.v y).card = t := (A.bal y).1

theorem visits (y : Y) :
    let m := (t - (fiber A.z y).card) / 2
    m ≤ (fiber A.u y).card ∧ m ≤ (fiber A.v y).card := by
  have h := A.bal y
  dsimp only at h ⊢
  omega

theorem visits_two (ht : t = 4) {y : Y} (h : (fiber A.z y).card = 2) :
    (fiber A.u y).card = 1 ∧ (fiber A.v y).card = 1 := by
  have hi := A.bal y
  dsimp only at hi
  omega

end Frame
end BAM.OddCase

/-! Counting the cut points, and the vertices needing an upper jump bound. -/
namespace BAM.OddCase
open Finset
variable {X Y E I : Type} [Fintype X] [Fintype Y] [Fintype E] [Fintype I]
    [DecidableEq X] [DecidableEq Y] [DecidableEq I] {s t q : ℕ}

def doubles (z : X → Y) := univ.filter (fun y => (fiber z y).card = 2)

theorem doubles_card (z : X → Y)
    (hz : ∀ y, 1 ≤ (fiber z y).card ∧ (fiber z y).card ≤ 2) :
    Fintype.card Y + (doubles z).card = Fintype.card X := by
  rw [doubles, card_filter, ← fiber_all z]
  have he : Fintype.card Y = ∑ _y : Y, (1 : ℕ) := by simp
  rw [he, ← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  have := hz y
  split <;> omega

namespace Frame

variable {B : Board X Y E s t} (A : Frame B q I)

def internal (y : Y) := (t - (fiber A.z y).card) / 2

def oddEnd (y : Y) := (t - (fiber A.z y).card) % 2

def exceptional := univ.filter fun i => s = 3 ∧ t = 4 ∧ A.u i ∈ doubles A.z

theorem except_count (hs : s = 3) (ht : t = 4) :
    A.exceptional.card = (doubles A.z).card := by
  have he : A.exceptional = univ.filter (fun i => A.u i ∈ doubles A.z) := by
    ext i
    simp [exceptional,hs,ht]
  rw [he, ← sum_card_fiberwise_eq_card_filter]
  have hh : ∀ y ∈ doubles A.z, (fiber A.u y).card = 1 := by
    intro y hy
    exact (A.visits_two ht (mem_filter.mp hy).2).1
  change (∑ y ∈ doubles A.z, (fiber A.u y).card) = _
  rw [sum_congr rfl hh]
  simp

theorem steps_le {k : ℕ} (hk : k + ∑ y, A.internal y = Fintype.card I) :
    2*k ≤ Fintype.card Y := by
  have ha : ∀ y, (fiber A.u y).card + (fiber A.v y).card ≤ 2*A.internal y+1 := by
    intro y
    have := A.hits y
    unfold internal
    omega
  have hb := sum_le_sum (s := univ) (fun y _ => ha y)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, fiber_all, fiber_all] at hb
  simp only [sum_const, card_univ, smul_eq_mul, mul_one] at hb
  omega

variable [Nonempty Y]
include A in
theorem size_lt (ht : s < t) : Fintype.card Y < Fintype.card X := by
  classical
  have he := B.card_left.symm.trans B.card_right
  have hn : 0 < Fintype.card Y := Fintype.card_pos
  have hh := Nat.mul_lt_mul_of_pos_left ht hn
  rw [← he] at hh
  exact Nat.lt_of_mul_lt_mul_right hh

theorem tight (hs : s = 2*q+1) (hq : 1 ≤ q) (ht : t = s+1) {k : ℕ}
    (hk : k + ∑ y, A.internal y = Fintype.card I) :
    ∃ r : ℕ, 0 < r ∧ Fintype.card X = (2*q+2)*r ∧ Fintype.card Y = (2*q+1)*r ∧
      (doubles A.z).card = r ∧ max 1 k = q*r := by
  have hlo : ∀ y, 1 ≤ (fiber A.z y).card ∧ (fiber A.z y).card ≤ 2 :=
    fun y => ⟨(A.high y).1, (A.high y).2 ht⟩
  let r := (doubles A.z).card
  have he : Fintype.card Y + r = Fintype.card X := doubles_card A.z hlo
  have hr : 0 < r := by have := A.size_lt (by omega); omega
  classical
  have hd := B.card_left.symm.trans B.card_right
  rw [ht, hs, ← he] at hd
  have hy : Fintype.card Y = (2*q+1)*r := by
    rw [Nat.add_mul, Nat.mul_add (Fintype.card Y) (2*q+1) 1, Nat.mul_one, Nat.mul_comm r] at hd
    omega
  have hx : Fintype.card X = (2*q+2)*r := by
    rw [← he, hy]
    ring
  have hm : ∀ y, A.internal y = q := by
    intro y
    unfold internal
    have := hlo y
    omega
  simp only [hm, sum_const, card_univ, smul_eq_mul] at hk
  rw [A.size, ← he, Nat.mul_add, Nat.mul_comm q (Fintype.card Y)] at hk
  have hm' := Nat.mul_pos hq hr
  exact ⟨r,hr,hx,hy,rfl,by omega⟩

theorem widths (hs : s = 2*q+1) (hq : 1 ≤ q) (ht : s < t) {k : ℕ}
    (hk : k + ∑ y, A.internal y = Fintype.card I) :
    2 * max 1 k ≤ Fintype.card X ∧ A.exceptional.card ≤ max 1 k := by
  constructor
  · have := A.steps_le hk
    have := A.size_lt ht
    have : 0 < Fintype.card Y := Fintype.card_pos
    omega
  · by_cases h : s = 3 ∧ t = 4
    · obtain ⟨r,_,_,_,he,he'⟩ := A.tight hs hq (by omega) hk
      rw [A.except_count h.1 h.2,he,he',show q = 1 by omega,one_mul]
    · have he : A.exceptional = ∅ := by
        ext i
        simp only [exceptional, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        exact fun hh => h ⟨hh.1,hh.2.1⟩
      simp [he]

end Frame
end BAM.OddCase

/-! Sorting and compressing sparse keys in the odd case of Proposition 4. -/
namespace BAM.OddRank
open Finset

variable {I : Type} [Fintype I]

theorem bij_of_labels {f : I → ℕ} (hf : Function.Injective f)
    (h : ∀ i, 1 ≤ f i ∧ f i ≤ Fintype.card I) :
    Set.BijOn f Set.univ (Set.Icc 1 (Fintype.card I)) := by
  have sub : univ.image f ⊆ Icc 1 (Fintype.card I) := by
    intro _ he
    obtain ⟨i, _, rfl⟩ := mem_image.mp he
    exact mem_Icc.mpr (h i)
  have eq := eq_of_subset_of_card_le sub (by simp [card_image_of_injective _ hf])
  refine ⟨fun i _ => h i, hf.injOn, fun j hj => ?_⟩
  have hij : j ∈ univ.image f := eq.symm ▸ mem_Icc.mpr hj
  obtain ⟨i, _, hi⟩ := mem_image.mp hij
  exact ⟨i, Set.mem_univ _, hi⟩

section
variable {M : Type} [LinearOrder M] {f : I → M}

def index (f : I → M) (i : I) : ℕ := (univ.filter (fun j => f j ≤ f i)).card

theorem index_range (f : I → M) (i : I) : 1 ≤ index f i ∧ index f i ≤ Fintype.card I :=
  ⟨card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, le_rfl⟩⟩, card_le_univ _⟩

theorem index_lt {i j : I} (h : f i < f j) : index f i < index f j := by
  apply card_lt_card
  refine ⟨?_, fun hc => ?_⟩
  · exact fun k hk => mem_filter.mpr ⟨mem_univ _, le_trans (mem_filter.mp hk).2 h.le⟩
  · have hh := hc (mem_filter.mpr ⟨mem_univ j, le_rfl⟩)
    exact h.not_ge (mem_filter.mp hh).2

theorem index_inj (hf : Function.Injective f) : Function.Injective (index f) := by
  intro i j e
  apply hf
  rcases lt_trichotomy (f i) (f j) with h|h|h
  · exact False.elim ((index_lt h).ne e)
  · exact h
  · exact False.elim ((index_lt h).ne e.symm)
end

theorem order_exists (a : I → ℕ) :
    ∃ l : I → ℕ, Function.Injective l ∧ (∀ i, 1 ≤ l i ∧ l i ≤ Fintype.card I) ∧
      ∀ i j, l i < l j → a i ≤ a j := by
  let key := fun i => toLex (a i, Fintype.equivFin I i)
  refine ⟨index key, index_inj ?_, index_range key, ?_⟩
  · intro i j h
    exact (Fintype.equivFin I).injective (congrArg (fun k => (ofLex k).2) h)
  · intro i j hij
    by_contra! hj
    exact hij.asymm (index_lt (f := key) (Prod.Lex.lt_iff.mpr (.inl hj)))

def rank (w : I → ℕ) : I → ℕ := index (fun i => OrderDual.toDual (w i))

variable {w : I → ℕ}

theorem rank_inj (hw : Function.Injective w) : Function.Injective (rank w) :=
  index_inj (fun _ _ h => hw h)

theorem rank_range (w : I → ℕ) (i : I) : 1 ≤ rank w i ∧ rank w i ≤ Fintype.card I :=
  index_range _ _

theorem rank_start (hw : Function.Injective w) (i : I) :
    Fintype.card I ≤ rank w i + w i := by
  have h := card_filter_add_card_filter_not (s := univ) (fun j => w i ≤ w j)
  rw [card_univ] at h
  rw [← h]
  refine Nat.add_le_add_left ?_ _
  have ht : (univ.filter (fun j => ¬w i ≤ w j)).card ≤ (range (w i)).card :=
    card_le_card_of_injOn w
      (fun _ hj => mem_range.mpr (lt_of_not_ge (mem_filter.mp hj).2)) hw.injOn
  simpa using ht

theorem rank_step (hw : Function.Injective w) {i j : I} {r : ℕ}
    (h : w j ≤ w i + r) : rank w i ≤ rank w j + r := by
  let S := (univ.filter (fun k => w i ≤ w k))
  have hh := card_filter_add_card_filter_not (s := S) (fun k => w j ≤ w k)
  change S.card ≤ _
  rw [← hh]
  refine Nat.add_le_add (card_le_card (filter_subset_filter _ (filter_subset _ _))) ?_
  have ht : (S.filter (fun k => ¬ w j ≤ w k)).card ≤ (Ico (w i) (w j)).card :=
    card_le_card_of_injOn w (fun k hk => by
      obtain ⟨h₁, h₂⟩ := mem_filter.mp hk
      exact mem_Ico.mpr ⟨(mem_filter.mp h₁).2, lt_of_not_ge h₂⟩) hw.injOn
  rw [Nat.card_Ico] at ht
  omega

end BAM.OddRank

/-! Cut a permutation at specified starts. On each remaining circuit
choose a starting position outside the exceptional set when possible. -/

namespace BAM.OddRank
open Finset Equiv.Perm
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (σ : Equiv.Perm I) (J D : Finset I)

def orb (i : I) := univ.filter (fun k => σ.SameCycle i k)

theorem orb_spec {i k : I} : k ∈ orb σ i ↔ σ.SameCycle i k := by simp [orb]

theorem orb_eq {i k : I} (h : k ∈ orb σ i) : orb σ k = orb σ i := by
  ext t
  rw [orb_spec, orb_spec]
  have hs := (orb_spec σ).mp h
  exact ⟨hs.trans, hs.symm.trans⟩

theorem orb_step (i : I) : orb σ (σ i) = orb σ i :=
  orb_eq σ ((orb_spec σ).mpr (SameCycle.refl σ i).apply_right)

theorem back_mem (i : I) (n : ℕ) : (σ.symm^[n]) i ∈ orb σ i := by
  induction n with
  | zero => exact (orb_spec σ).mpr (SameCycle.refl σ i)
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (orb_spec σ).mpr ((orb_spec σ).mp ih).symm_apply_right

theorem rep_exists (S : Finset I) :
    ∃ i : I, S.Nonempty → i ∈ S ∧ (i ∈ D → S ⊆ D) := by
  by_cases h : S.Nonempty
  · by_cases hs : S ⊆ D
    · obtain ⟨i, hi⟩ := h
      exact ⟨i, fun _ => ⟨hi, fun _ => hs⟩⟩
    · obtain ⟨i, hi, hd⟩ := not_subset.mp hs
      exact ⟨i, fun _ => ⟨hi, fun he => (hd he).elim⟩⟩
  · exact ⟨Classical.arbitrary I, fun he => (h he).elim⟩

def rep (S : Finset I) : I := (rep_exists D S).choose

theorem rep_spec (i : I) :
    rep D (orb σ i) ∈ orb σ i ∧ (rep D (orb σ i) ∈ D → orb σ i ⊆ D) :=
  (rep_exists D (orb σ i)).choose_spec ⟨i, back_mem σ i 0⟩

def hit (i : I) : Prop := ∃ j ∈ orb σ i, j ∈ J

def mark (i : I) : Prop := i ∈ J ∨ (¬hit σ J i ∧ i = rep D (orb σ i))

theorem has_mark (i : I) : ∃ n : ℕ, mark σ J D ((σ.symm^[n]) i) := by
  have h : ∃ j ∈ orb σ i, mark σ J D j := by
    by_cases hi : hit σ J i
    · obtain ⟨j, hj, hJ⟩ := hi
      exact ⟨j, hj, .inl hJ⟩
    · have hm := (rep_spec σ D i).1
      exact ⟨_, hm, .inr (by simpa [hit, orb_eq σ hm] using hi)⟩
  obtain ⟨j, hj, hm⟩ := h
  obtain ⟨n, hs⟩ := ((orb_spec σ).mp hj).inv.exists_nat_pow_eq
  rw [coe_pow, coe_inv] at hs
  exact ⟨n, hs.symm ▸ hm⟩

def depth (i : I) : ℕ := Nat.find (has_mark σ J D i)

def root (i : I) := (σ.symm^[depth σ J D i]) i

theorem marked (i : I) : mark σ J D (root σ J D i) :=
  Nat.find_spec (has_mark σ J D i)

theorem first {i : I} {n : ℕ} (h : mark σ J D ((σ.symm^[n]) i)) :
    depth σ J D i ≤ n :=
  Nat.find_min' (has_mark σ J D i) h

theorem depth_zero {i : I} (h : mark σ J D i) :
    depth σ J D i = 0 := Nat.eq_zero_of_le_zero (first σ J D (n := 0) h)

theorem depth_next {i : I} (h : ¬ mark σ J D (σ i)) :
    depth σ J D (σ i) = depth σ J D i + 1 := by
  have hstep : ∀ n : ℕ, (σ.symm^[n+1]) (σ i) = (σ.symm^[n]) i :=
    fun n => by rw [Function.iterate_succ_apply, σ.symm_apply_apply]
  apply le_antisymm
  · apply first σ J D
    rw [hstep]
    exact marked σ J D i
  · have hn := marked σ J D (σ i)
    unfold root at hn
    cases he : depth σ J D (σ i) with
    | zero => rw [he] at hn; exact (h hn).elim
    | succ n =>
      rw [he, hstep] at hn
      exact Nat.succ_le_succ (first σ J D hn)

theorem root_next {i : I} (h : ¬ mark σ J D (σ i)) :
    root σ J D (σ i) = root σ J D i := by
  rw [root, depth_next σ J D h, Function.iterate_succ_apply, σ.symm_apply_apply]
  rfl

theorem root_open {i : I} (h : hit σ J i) : root σ J D i ∈ J := by
  rcases marked σ J D i with h'|⟨h', _⟩
  · exact h'
  · apply False.elim
    apply h'
    unfold hit root
    rw [orb_eq σ (back_mem σ i _)]
    exact h

theorem root_closed {i : I} (h : ¬ hit σ J i) : root σ J D i = rep D (orb σ i) := by
  rcases marked σ J D i with h'|⟨_, h'⟩
  · exact (h ⟨_, back_mem σ i _, h'⟩).elim
  · unfold root at h'
    rw [orb_eq σ (back_mem σ i _)] at h'
    exact h'

theorem depth_short (i : I) : depth σ J D i < (orb σ i).card := by
  let d := depth σ J D i
  let b := fun n : ℕ => (σ.symm^[n]) i
  have hh : ∀ m n : ℕ, m < n → n ≤ d → b m ≠ b n := by
    intro m n hl hn he
    have h0 : mark σ J D ((σ.symm^[d - n + m]) i) := by
      rw [Function.iterate_add_apply]
      change mark σ J D ((σ.symm^[d - n]) (b m))
      rw [he]
      unfold b
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hn]
      exact marked σ J D i
    have hu : d ≤ d - n + m := first σ J D h0
    omega
  have hb : (range (d+1)).card ≤ (orb σ i).card := by
    refine card_le_card_of_injOn b (fun n _ => back_mem σ i n) ?_
    intro m hm n hn he
    obtain hmn|hmn|hmn := lt_trichotomy m n
    · exact (hh m n hmn (Nat.le_of_lt_succ (mem_range.mp hn)) he).elim
    · exact hmn
    · exact (hh n m hmn (Nat.le_of_lt_succ (mem_range.mp hm)) he.symm).elim
  rw [card_range] at hb
  exact hb

theorem depth_bound (i : I) : depth σ J D i < Fintype.card I :=
  (depth_short σ J D i).trans_le (card_le_univ _)

theorem root_depth_inj {i j : I} (hr : root σ J D i = root σ J D j)
    (hd : depth σ J D i = depth σ J D j) : i = j := by
  unfold root at hr
  rw [hd] at hr
  exact (σ.symm.injective.iterate _) hr

end
end BAM.OddRank

/-! Give each paired edge a rank. Open walks use sparse round-robin keys.
A closed walk has its own block. Reverse a whole block only when every
successor belongs to the exceptional set. Compress all keys by sorting. -/
namespace BAM.OddRank
open Finset
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (σ : Equiv.Perm I) (J D : Finset I) (r : ℕ)

def num (T : Finset I) (i : I) : ℕ :=
  if h : i ∈ T then (Fintype.equivFin T ⟨i,h⟩).val else 0

theorem num_lt {T : Finset I} {i : I} (h : i ∈ T) : num T i < T.card := by
  rw [num, dif_pos h]
  simpa using (Fintype.equivFin T ⟨i,h⟩).isLt

theorem num_inj {T : Finset I} {i j : I} (hi : i ∈ T) (hj : j ∈ T)
    (h : num T i = num T j) : i = j := by
  rw [num, num, dif_pos hi, dif_pos hj] at h
  exact congrArg Subtype.val ((Fintype.equivFin T).injective (Fin.ext h))

theorem block_lt {a b d e R : ℕ} (h : d < R) (hab : a < b) :
    a * R + d < b * R + e := by
  have hu := Nat.mul_le_mul_right R hab
  rw [Nat.succ_mul] at hu
  omega

theorem block_eq {a b d e R : ℕ} (hd : d < R) (he : e < R)
    (h : a * R + d = b * R + e) : a = b ∧ d = e := by
  rcases lt_trichotomy a b with hh|rfl|hh
  · exact ((block_lt hd hh).ne h).elim
  · exact ⟨rfl, Nat.add_left_cancel h⟩
  · exact ((block_lt he hh).ne h.symm).elim

def offset (i : I) : ℕ :=
  if orb σ i ⊆ D then Fintype.card I - 1 - depth σ J D i else depth σ J D i

theorem offset_lt (i : I) : offset σ J D i < Fintype.card I := by
  have h := depth_bound σ J D i
  unfold offset
  split <;> omega

def key (i : I) : ℕ :=
  if hit σ J i then depth σ J D i * r + num J (root σ J D i)
  else Fintype.card I * r +
    (num univ (root σ J D i) * Fintype.card I + offset σ J D i)

theorem key_open (hJ : J.card ≤ r) {i : I} (hi : hit σ J i) :
    key σ J D r i < Fintype.card I * r := by
  rw [key, ite_eq_left hi]
  exact (Nat.add_zero _).subst
    (block_lt (e := 0) ((num_lt (root_open σ J D hi)).trans_le hJ) (depth_bound σ J D i))

theorem key_closed {i : I} (hi : ¬hit σ J i) : Fintype.card I * r ≤ key σ J D r i := by
  rw [key, ite_eq_right hi]
  exact Nat.le_add_right _ _

theorem key_inj (hJ : J.card ≤ r) : Function.Injective (key σ J D r) := by
  intro i j h
  by_cases hi : hit σ J i
  · by_cases hj : hit σ J j
    · have h₁ := root_open σ J D hi
      have h₂ := root_open σ J D hj
      rw [key, key, ite_eq_left hi, ite_eq_left hj] at h
      obtain ⟨hd, hn⟩ := block_eq ((num_lt h₁).trans_le hJ) ((num_lt h₂).trans_le hJ) h
      exact root_depth_inj σ J D (num_inj h₁ h₂ hn) hd
    · exact ((lt_of_lt_of_le (key_open σ J D r hJ hi) (key_closed σ J D r hj)).ne h).elim
  · by_cases hj : hit σ J j
    · exact ((lt_of_lt_of_le (key_open σ J D r hJ hj) (key_closed σ J D r hi)).ne h.symm).elim
    rw [key, key, ite_eq_right hi, ite_eq_right hj] at h
    obtain ⟨hn, ho⟩ :=
      block_eq (offset_lt σ J D i) (offset_lt σ J D j) (Nat.add_left_cancel h)
    have hr := num_inj (mem_univ _) (mem_univ _) hn
    have he : orb σ i = orb σ j := by
      have h₁ : orb σ (root σ J D i) = orb σ i := orb_eq σ (back_mem σ i _)
      have h₂ : orb σ (root σ J D j) = orb σ j := orb_eq σ (back_mem σ j _)
      exact h₁.symm.trans ((congrArg (orb σ) hr).trans h₂)
    apply root_depth_inj σ J D hr
    have h₁ := depth_bound σ J D i
    have h₂ := depth_bound σ J D j
    rw [offset, offset, he] at ho
    split at ho <;> omega

theorem key_start (hJ : J.card ≤ r) {i : I} (hi : i ∈ J) : key σ J D r i < r := by
  have hhit : hit σ J i := ⟨i, back_mem σ i 0, hi⟩
  rw [key, ite_eq_left hhit, depth_zero σ J D (.inl hi), zero_mul, zero_add]
  exact (num_lt (root_open σ J D hhit)).trans_le hJ

theorem key_step (hr : 0 < r) (hD : D.card ≤ r) {i : I} (hi : σ i ∉ J) :
    key σ J D r (σ i) ≤ key σ J D r i + r ∧
    (σ i ∈ D → key σ J D r i ≤ key σ J D r (σ i) + 1) := by
  have he : hit σ J (σ i) ↔ hit σ J i := by unfold hit; rw [orb_step]
  by_cases h : hit σ J i
  · have hn : ¬mark σ J D (σ i) := fun hm => (hm.elim hi (fun hh => hh.1 (he.mpr h)))
    rw [key, key, ite_eq_left h, ite_eq_left (he.mpr h), root_next σ J D hn, depth_next σ J D hn,
        Nat.add_mul, one_mul]
    omega
  · have hh := mt he.mp h
    have heq : root σ J D (σ i) = root σ J D i := by
      rw [root_closed σ J D hh, root_closed σ J D h, orb_step]
    rw [key, key, ite_eq_right h, ite_eq_right hh, heq, offset, offset, orb_step]
    have h₁ := depth_bound σ J D i
    have h₂ := depth_bound σ J D (σ i)
    by_cases hm : mark σ J D (σ i)
    · rw [depth_zero σ J D hm]
      by_cases hd : orb σ i ⊆ D
      · have hl := (depth_short σ J D i).trans_le ((card_le_card hd).trans hD)
        rw [ite_eq_left hd, ite_eq_left hd]
        omega
      · have hu : σ i ∉ D := by
          intro hs
          have hm' := (hm.resolve_left hi).2
          rw [orb_step] at hm'
          exact hd ((rep_spec σ D i).2 (hm' ▸ hs))
        rw [ite_eq_right hd, ite_eq_right hd]
        exact ⟨by omega, fun hs => (hu hs).elim⟩
    · rw [depth_next σ J D hm]
      split <;> omega

theorem walk_ranks (hr : 0 < r) (hJ : J.card ≤ r) (hD : D.card ≤ r) :
    ∃ l : I → ℕ, Function.Injective l ∧ (∀ i, 1 ≤ l i ∧ l i ≤ Fintype.card I) ∧
      (∀ i ∈ J, Fintype.card I + 1 ≤ l i + r) ∧
      ∀ i, σ i ∉ J → l i ≤ l (σ i) + r ∧ (σ i ∈ D → l (σ i) ≤ l i + 1) := by
  have hw := key_inj σ J D r hJ
  refine ⟨rank _, rank_inj hw, rank_range _, ?_, ?_⟩
  · intro i hi
    have h₀ := key_start σ J D r hJ hi
    have h₁ := rank_start hw i
    omega
  · intro i hi
    obtain ⟨hd, hu⟩ := key_step σ J D r hr hD hi
    exact ⟨rank_step hw hd, fun h => rank_step hw (hu h)⟩

end
end BAM.OddRank
