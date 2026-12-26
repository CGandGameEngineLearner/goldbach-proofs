import Conjectures.TriangleLogSaving.Ol04.RiskGraph
import Mathlib.Data.Finset.Sort
namespace OL.RiskData
open Finset
open scoped Classical

private theorem meet_iff {P Q : Finset ℕ} {p q : ℕ} (hp : fits P p) (hq : fits Q q) :
    meet p q = true ↔ ∃ x ∈ D, x ∈ P ∧ x ∈ Q := by
  rw [meet,bne_iff_ne]
  constructor
  · intro hn
    obtain ⟨x,hx⟩ := Nat.exists_testBit_of_ne_zero hn
    simp only [Nat.testBit_and,Bool.and_eq_true,full,Nat.testBit_two_pow_sub_one,
      decide_eq_true_eq] at hx
    have hxD : x ∈ D := mem_range.mpr hx.1.1
    exact ⟨x,hxD,(hp x hxD).mp hx.1.2,(hq x hxD).mp hx.2⟩
  · rintro ⟨x,hx,h1,h2⟩ he
    have h : (full &&& p &&& q).testBit x = true := by
      simp only [Nat.testBit_and,Bool.and_eq_true,full,Nat.testBit_two_pow_sub_one,
        decide_eq_true_eq]
      exact ⟨⟨mem_range.mp hx,(hp x hx).mpr h1⟩,(hq x hx).mpr h2⟩
    rw [he] at h
    simp at h

private theorem comp_fit {P : Finset ℕ} {p : ℕ} (hp : fits P p) :
    fits (D \ P) (p ^^^ full) := by
  intro x hx
  have hlt : x < 171 := mem_range.mp hx
  simp only [Nat.testBit_xor,full,Nat.testBit_two_pow_sub_one,decide_eq_true hlt,
    mem_sdiff,hx,true_and,← hp x hx]
  cases p.testBit x <;> decide

private theorem comp_lin {P : Finset ℕ} {m : ℕ → ℝ} (hp : lin P m = 0) :
    lin (D \ P) m = 0 := by
  calc
    _ = -lin P m := by
      unfold lin
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro x hx
      by_cases he : x ∈ P <;> simp [hx,he]
    _ = 0 := by rw [hp,neg_zero]

set_option maxRecDepth 4096 in
private theorem sameSide_of_lin {P Q : Finset ℕ} {p q : ℕ} (hp : fits P p) (hq : fits Q q)
    {m : ℕ → ℝ} (hm : ∀ x ∈ D, 0 < m x) (hP : lin P m = 0) (hQ : lin Q m = 0) :
    sameSide p q = true := by
  rw [sameSide,Bool.or_eq_true,Bool.not_eq_true',Bool.eq_false_iff]
  by_cases h : meet p q = true
  · exact Or.inl h
  right
  intro he
  obtain ⟨x,hx,hxp,hxq⟩ := (meet_iff (comp_fit hp) (comp_fit hq)).mp he
  have hne : x ∉ P := (mem_sdiff.mp hxp).2
  have hne' : x ∉ Q := (mem_sdiff.mp hxq).2
  have hl : 0 < lin P m + lin Q m := by
    unfold lin
    rw [← sum_add_distrib]
    refine sum_pos' ?_ ⟨x,hx,?_⟩
    · intro y hy
      by_cases hp' : y ∈ P
      · have hq' : y ∉ Q := fun hq' => h ((meet_iff hp hq).mpr ⟨y,hy,hp',hq'⟩)
        simp [hp',hq']
      · by_cases hq' : y ∈ Q
        · simp [hp',hq']
        · simp only [hp',hq',ite_false]
          exact add_nonneg (hm y hy).le (hm y hy).le
    · simp only [hne,hne',ite_false]
      exact add_pos (hm x hx) (hm x hx)
  rw [hP,hQ,add_zero] at hl
  exact (lt_irrefl 0) hl

private theorem compat_of_lin {P Q : Finset ℕ} {p q : ℕ} (hp : fits P p) (hq : fits Q q)
    {m : ℕ → ℝ} (hm : ∀ x ∈ D, 0 < m x) (hP : lin P m = 0) (hQ : lin Q m = 0) :
    compat p q = true := by
  simp only [compat,Bool.and_eq_true]
  exact ⟨⟨sameSide_of_lin hp hq hm hP hQ,
    sameSide_of_lin (comp_fit hp) hq hm (comp_lin hP) hQ⟩,
    sameSide_of_lin hp (comp_fit hq) hm hP (comp_lin hQ)⟩

theorem impossible : ¬ risk (insert 134 (r 21)) := by
  rintro ⟨F,hF,m,hm,h0,hlin⟩
  obtain ⟨hs,h3⟩ := mem_powersetCard.mp hF
  obtain ⟨A,B',C,nAB,nAC,nBC,rfl⟩ := card_eq_three.mp h3
  obtain ⟨a,ha,rfl⟩ := mem_image.mp (hs (show A ∈ _ from by simp))
  obtain ⟨b,hb,rfl⟩ := mem_image.mp (hs (show B' ∈ _ from by simp))
  obtain ⟨c,hc,rfl⟩ := mem_image.mp (hs (show C ∈ _ from by simp))
  let S : Finset ℕ := {a,b,c}
  have hs3 : S.card = 3 := card_eq_three.mpr
    ⟨a,b,c,fun e => nAB (congrArg r e),fun e => nAC (congrArg r e),
      fun e => nBC (congrArg r e),rfl⟩
  have hS : S ⊆ I \ L := by
    intro i hi
    simp [S] at hi
    rcases hi with rfl|rfl|rfl
    · exact ha
    · exact hb
    · exact hc
  have hp (i : ℕ) (hi : i ∈ S) : lin (r i) m = 0 := by
    apply hlin
    simp [S] at hi
    rcases hi with rfl|rfl|rfl <;> simp
  have hn (i : ℕ) (hi : i ∈ S) : i ∈ neigh := by
    obtain ⟨hiI,hiL⟩ := mem_sdiff.mp (hS hi)
    simp only [neigh,List.mem_filter,List.mem_range,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨mem_range.mp hiI,hiL,compat_of_lin
      (fits_RR (i := 21) (by decide) 134) (fits_R hiI) hm h0 (hp i hi)⟩
  have step {i j : ℕ} (hi : i ∈ S) (hj : j ∈ S) (hij : i < j)
      {xs : List ℕ} (hj' : j ∈ xs) : j ∈ along i xs := by
    simp only [along,List.mem_filter,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨hj',hij,compat_of_lin (fits_R (mem_sdiff.mp (hS hi)).1)
      (fits_R (mem_sdiff.mp (hS hj)).1) hm (hp i hi) (hp j hj)⟩
  obtain ⟨i,j,k,he⟩ := List.length_eq_three.mp
    (show (S.sort (· ≤ ·)).length = 3 by rw [length_sort,hs3])
  have hset : S = {i,j,k} := by
    rw [← sort_toFinset S (· ≤ ·),he];simp
  have hi : i ∈ S := by rw [hset];simp
  have hj : j ∈ S := by rw [hset];simp
  have hk : k ∈ S := by rw [hset];simp
  have hlt := (sortedLT_sort S).pairwise
  rw [he] at hlt
  obtain ⟨hij,hl⟩ := List.pairwise_cons.mp hlt
  have hj' := step hi hj (hij j (by simp)) (hn j hj)
  have hk' := step hj hk ((List.pairwise_cons.mp hl).1 k (by simp))
    (step hi hk (hij k (by simp)) (hn k hk))
  have hh := List.all_eq_true.mp (List.all_eq_true.mp triangular i (hn i hi)) j hj'
  have hnil : along j (along i neigh) = [] := List.isEmpty_iff.mp hh
  rw [hnil] at hk'
  simp at hk'
end OL.RiskData
