import Mathlib

/-!
Rounding indivisible assignments with lower and upper quotas by two applications
of Hall's theorem. The two matchings are combined by a fixed point argument.
-/
namespace WAM.CutRound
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

lemma allocate (w : E → I → ℕ) (hw : ∀ e, ∑ i, w e i = 12) :
    ∃ F : E → I, (∀ e, 0 < w e (F e)) ∧
      ∀ i, let n := (univ.filter (fun e => F e = i)).card
           let u := ∑ e, w e i
           12 * n ≤ u + 11 ∧ u ≤ 12 * n + 11 := by
  classical
  let u := fun i => ∑ e, w e i
  let lo := fun i => u i / 12
  let hi := fun i => (u i + 11) / 12
  have hl : ∀ i, 12 * lo i ≤ u i := by intro i; unfold lo; omega
  have hh : ∀ i, u i ≤ 12 * hi i := by intro i; unfold hi; omega
  have hle : ∀ i, lo i ≤ hi i := by intro i; specialize hl i; specialize hh i; omega
  obtain ⟨f, hf, hfw⟩ := upper_matching 12 (by decide) w hi hw hh
  obtain ⟨g, hg, hgw⟩ := lower_matching 12 (by decide) w lo hw hl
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
  change 12 * S.card ≤ u i + 11 ∧ u i ≤ 12 * S.card + 11
  unfold hi at hu'
  unfold lo at hd'
  omega

end WAM.CutRound
