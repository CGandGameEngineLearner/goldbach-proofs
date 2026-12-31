import Conjectures.TriangleLogSaving.Dn06.Base

open Finset DN03
open scoped Classical
noncomputable section
namespace JDN


/-- The parity reading counts links whose endpoints have the same label. -/
private def equalMark (S : Finset ℕ) (x y : ℕ) :=
  if x ∈ S ↔ y ∈ S then (1 : ℕ) else 0

private def origins (h : ℕ) := A.filter fun x => (x+h) % k ∈ A

private lemma insideCount {S : Finset ℕ} (hs : S ⊆ A) (h : ℕ) :
    C S h = ((origins h).filter fun x => x ∈ S ∧ (x+h) % k ∈ S).card := by
  apply congrArg Finset.card
  ext x
  simp only [origins,mem_filter]
  exact ⟨fun h' => ⟨⟨hs h'.1,hs h'.2⟩,h'⟩,fun h' => h'.2⟩

private lemma marks {S : Finset ℕ} (hs : S ⊆ A) (h : ℕ) :
    b S h = (∑ x ∈ origins h, equalMark S x ((x+h) % k)) % 2 := by
  rw [b,insideCount hs,insideCount sdiff_subset,card_filter,card_filter,← sum_add_distrib]
  apply congrArg (· % 2)
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨ha,hb⟩ := mem_filter.mp hx
  by_cases h1 : x ∈ S <;> by_cases h2 : (x+h) % k ∈ S <;>
    simp [equalMark,mem_sdiff,ha,hb,h1,h2]

private lemma untouched {S T : Finset ℕ} {x : ℕ} (hx : x ∉ U S T) :
    x ∈ S ↔ x ∈ T := by
  simp only [U,mem_union,mem_sdiff] at hx
  tauto

private lemma flips {S T : Finset ℕ} {x y : ℕ}
    (h : (x ∈ U S T ∧ y ∉ U S T) ∨ (y ∈ U S T ∧ x ∉ U S T)) :
    equalMark S x y + equalMark T x y = 1 := by
  simp only [U,mem_union,mem_sdiff] at h
  unfold equalMark
  split_ifs <;> first | rfl | tauto

lemma probe {j h a z : ℕ} (he : links h a z)
    (jz : (j = a ∧ forces z) ∨ (j = z ∧ forces a))
    (other : ∀ x y, links h x y → (x = a ∧ y = z) ∨ (forces x ∧ forces y)) : reads j h := by
  intro S T hs ht hst hj
  obtain ⟨ha,hz,rfl⟩ := he
  have hm : a ∈ origins h := mem_filter.mpr ⟨ha,hz⟩
  have h1 : equalMark S a ((a+h) % k) + equalMark T a ((a+h) % k) = 1 := by
    apply flips
    rcases jz with ⟨rfl,hf⟩ | ⟨rfl,hf⟩
    · exact Or.inl ⟨hj,hf S T hs ht hst⟩
    · exact Or.inr ⟨hj,hf S T hs ht hst⟩
  have rest : (∑ x ∈ (origins h).erase a, equalMark S x ((x+h) % k)) =
      (∑ x ∈ (origins h).erase a, equalMark T x ((x+h) % k)) := by
    refine sum_congr rfl fun x hx => ?_
    obtain ⟨hne,ho⟩ := mem_erase.mp hx
    obtain ⟨hxa,hya⟩ := mem_filter.mp ho
    obtain ⟨fx,fy⟩ := (other x ((x+h) % k) ⟨hxa,hya,rfl⟩).resolve_left (fun hh => hne hh.1)
    simp only [equalMark,untouched (fx S T hs ht hst),untouched (fy S T hs ht hst)]
  rw [marks hs,marks ht,← add_sum_erase _ _ hm,← add_sum_erase _ (fun x => equalMark T x ((x+h) % k)) hm,rest]
  omega

lemma singleton {h a z : ℕ} (he : links h a z)
    (only : ∀ x y, links h x y → x = a ∧ y = z) : C A h = 1 := by
  apply card_eq_one.mpr
  refine ⟨a,?_⟩
  ext x
  rw [mem_filter,mem_singleton]
  constructor
  · exact fun hx => (only x ((x+h) % k) ⟨hx.1,hx.2,rfl⟩).1
  · rintro rfl
    exact ⟨he.1,he.2.2.symm ▸ he.2.1⟩

lemma finish (L P Q : Finset ℕ) (f : ℕ → ℕ) (p1 : P ⊆ Icc 1 (k/2))
    (p2 : P.card = 24) (p3 : ∀ h ∈ P, C A h = 1)
    (q1 : Q ⊆ Icc 1 (k/2)) (q2 : Q.card = 75) (hq : P ⊆ Q)
    (r : ∀ h ∈ Q, reads (f h) h) (cov : (L \ P.image f).card ≤ 1)
    (trip : ∀ j ∈ L, 3 ≤ (Q.filter fun h => f h = j).card)
    (ineq : ∀ S T : Finset ℕ, S ⊆ A → T ⊆ A → same S T →
      2 * Nat.dist (G S) (G T) ≤ (L ∩ U S T).card) :
    (∃ H : Finset ℕ, H ⊆ Icc 1 (k/2) ∧ H.card = 24 ∧ (∀ h ∈ H, C A h = 1) ∧
      ∀ S T : Finset ℕ, S ⊆ A → T ⊆ A → same S T →
        (∀ h ∈ H, b S h = b T h) → G S = G T) ∧
    (∃ H : Finset ℕ, H ⊆ Icc 1 (k/2) ∧ H.card = 75 ∧
      ∀ S T : Finset ℕ, S ⊆ A → T ⊆ A → same S T →
        6 * Nat.dist (G S) (G T) ≤ (H.filter fun h => b S h ≠ b T h).card) := by
  refine ⟨⟨P,p1,p2,p3,?_⟩,⟨Q,q1,q2,?_⟩⟩
  · intro S T hs ht hst heq
    have sub : L ∩ U S T ⊆ L \ P.image f := by
      intro j hj
      obtain ⟨hl,hu⟩ := mem_inter.mp hj
      refine mem_sdiff.mpr ⟨hl,?_⟩
      intro hp
      obtain ⟨h,hh,rfl⟩ := mem_image.mp hp
      exact r h (hq hh) S T hs ht hst hu (heq h hh)
    have hle := (ineq S T hs ht hst).trans ((card_le_card sub).trans cov)
    exact Nat.eq_of_dist_eq_zero (by omega)
  · intro S T hs ht hst
    calc
      6 * Nat.dist (G S) (G T) ≤ (L ∩ U S T).card * 3 := by
        have := ineq S T hs ht hst
        omega
      _ = ∑ _ ∈ L ∩ U S T, (3:ℕ) := by rw [sum_const,smul_eq_mul]
      _ ≤ ∑ j ∈ L ∩ U S T, (Q.filter fun h => f h = j).card :=
        sum_le_sum fun j hj => trip j (mem_inter.mp hj).1
      _ = (Q.filter fun h => f h ∈ L ∩ U S T).card :=
        sum_card_fiberwise_eq_card_filter Q (L ∩ U S T) f
      _ ≤ _ := by
        apply card_le_card
        intro h hh
        obtain ⟨hm,hf⟩ := mem_filter.mp hh
        exact mem_filter.mpr ⟨hm,r h hm S T hs ht hst (mem_inter.mp hf).2⟩

end JDN
end
