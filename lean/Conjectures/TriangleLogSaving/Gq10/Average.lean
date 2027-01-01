import Mathlib

open Filter Finset
open scoped Classical

namespace DenseQ

private theorem bill {I : Type} (G : Finset I) (f : I → ℤ)
    (T : ℕ) (c : ℤ) (δ : ℝ) (good : ℕ → Prop)
    (hδ : 0 < δ) (hp : G.Nonempty) (ht : 1 ≤ T)
    (hf : ∀ i ∈ G, |f i| ≤ 1500*(T:ℤ) ∧ f i % 2 = 0)
    (h : ∀ b : ℤ, b % 2 = 0 → |b - c| ≤ 5000*(T:ℤ) →
      ((G.filter fun i => ¬ good (b + f i).toNat).card:ℝ) ≤ δ * G.card)
    (S : Finset ℕ) (hs : ∀ n ∈ S, Even n ∧ ¬ good n ∧ |(n:ℤ) - c| ≤ T) :
    (S.card:ℝ) ≤ (10001*T)*δ := by
  let B := (Icc (c-5000*T) (c+5000*T)).filter fun b => b % 2 = 0
  let F := fun b : ℤ => G.filter fun i => ¬ good (b + f i).toNat
  have hb : B.card ≤ 10001*T := by
    apply (card_filter_le _ _).trans
    rw [Int.card_Icc]
    omega
  have hi : S.card * G.card ≤ ∑ b ∈ B, (F b).card := by
    rw [← card_product, ← card_sigma]
    apply card_le_card_of_injOn (fun z : ℕ × I => (⟨(z.1:ℤ) - f z.2, z.2⟩ : Σ _ : ℤ, I))
    · rintro ⟨n,i⟩ hz
      obtain ⟨hn, hi⟩ := mem_product.mp hz
      obtain ⟨he, hng, hd⟩ := hs n hn
      obtain ⟨ha, ha'⟩ := hf i hi
      rw [Nat.even_iff] at he
      rw [abs_le] at hd ha
      simp only [mem_coe, mem_sigma, B, F, mem_filter, mem_Icc, sub_add_cancel,
        Int.toNat_natCast]
      exact ⟨⟨by omega, by omega⟩, hi, hng⟩
    · rintro ⟨n,i⟩ _ ⟨m,j⟩ _ he
      have hij : i = j := congrArg (fun z : Σ _ : ℤ, I => z.2) he
      subst j
      have he' : (n:ℤ) - f i = m - f i := congrArg Sigma.fst he
      congr 1
      omega
  have hg : 0 < (G.card:ℝ) := by exact_mod_cast card_pos.mpr hp
  have hd : 0 ≤ δ * G.card := by positivity
  apply le_of_mul_le_mul_right _ hg
  calc
    _ ≤ ∑ b ∈ B, ((F b).card:ℝ) := by exact_mod_cast hi
    _ ≤ ∑ _b ∈ B, δ * G.card := by
      apply sum_le_sum
      intro b hb'
      simp only [B, mem_filter, mem_Icc] at hb'
      exact h b hb'.2 (by rw [abs_le]; omega)
    _ = (B.card:ℝ) * (δ * G.card) := by simp
    _ ≤ (10001*T:ℝ) * (δ * G.card) := by gcongr; exact_mod_cast hb
    _ = _ := by ring

private theorem evenLower (X : ℕ) (hx : 1024 ≤ X) :
    X ≤ 3 * ((Ico X (2*X)).filter Even).card := by
  have h : (range (X/2)).card ≤ ((Ico X (2*X)).filter Even).card := by
    apply card_le_card_of_injOn (fun i => 2*((X+1)/2 + i))
    · intro i hi
      simp only [mem_coe, mem_range, mem_filter, mem_Ico, Nat.even_iff] at *
      omega
    · intro i _ j _ h
      dsimp at h
      omega
  rw [card_range] at h
  omega

private theorem cover (X n M : ℕ) (hx : 16016004000000000000000000 * (M+1) ≤ X)
    (hn : n ∈ Ico X (2*X)) :
    ∃ j ∈ range 32016000000000, let T := j * (X / 16016004000000000000000000)
      M ≤ T ∧ 1 ≤ T ∧ T ≤ X ∧ |(n:ℤ) - 2001000000000*T| ≤ T := by
  let r := X / 16016004000000000000000000
  let d := 2001000000000 * r
  let j := n / d
  have hd : 0 < d := by unfold d r; omega
  obtain ⟨hn₁, hn₂⟩ := mem_Ico.mp hn
  have hj : j < 32016000000000 := by
    apply (Nat.div_lt_iff_lt_mul hd).2
    unfold d r
    omega
  have hm := Nat.mod_lt n hd
  have he : n % d + 2001000000000 * (j*r) = n := by
    rw [mul_comm j r, ← mul_assoc]
    exact Nat.mod_add_div n d
  refine ⟨j, mem_range.mpr hj, ?_⟩
  change M ≤ j*r ∧ 1 ≤ j*r ∧ j*r ≤ X ∧ |(n:ℤ) - 2001000000000*(↑(j*r):ℤ)| ≤ ↑(j*r)
  rw [abs_le]
  change n % d < 2001000000000 * r at hm
  have hr : 16016004000000000000000000 * r ≤ X := Nat.mul_div_le _ _
  omega

theorem average {I : Type} (G : ℕ → Finset I) (f : ℕ → I → ℤ)
    (hp : ∀ᶠ T : ℕ in atTop, (G T).Nonempty)
    (hf : ∀ᶠ T : ℕ in atTop, ∀ i ∈ G T, |f T i| ≤ 1500*(T:ℤ) ∧ f T i % 2 = 0)
    (good : ℕ → Prop)
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ T : ℕ in atTop, ∀ b : ℤ, b % 2 = 0 →
      |b - 2001000000000*(T:ℤ)| ≤ 5000*(T:ℤ) →
        (((G T).filter fun i => ¬ good (b + f T i).toNat).card:ℝ) ≤ δ * (G T).card) :
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → 1024 ≤ X →
      let S := (Finset.Ico X (2*X)).filter Even
      ((@Finset.filter ℕ (fun n => ¬ good n) (fun _ => Classical.propDecidable _) S).card:ℝ) ≤ ε*S.card := by
  intro ε hε
  let δ := ε / (32016000000000 * 10001 * 3)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hp.and (hf.and (h δ hδ)))
  refine ⟨16016004000000000000000000 * (M+1), ?_⟩
  intro X hx hx'
  let S := (Ico X (2*X)).filter Even
  let D := S.filter fun n => ¬ good n
  let t := fun j : ℕ => j * (X / 16016004000000000000000000)
  let J := (range 32016000000000).filter fun j => M ≤ t j ∧ 1 ≤ t j ∧ t j ≤ X
  let F := fun j => D.filter fun (n : ℕ) => |(n:ℤ) - 2001000000000*(t j:ℤ)| ≤ t j
  have hs : D ⊆ J.biUnion F := by
    intro n hn
    have hv := cover X n M hx (mem_filter.mp (mem_filter.mp hn).1).1
    let j := hv.choose
    have hj := hv.choose_spec
    rw [mem_biUnion]
    refine ⟨j, ?_, ?_⟩
    · rw [mem_filter]
      exact ⟨hj.1,hj.2.1,hj.2.2.1,hj.2.2.2.1⟩
    · rw [mem_filter]
      exact ⟨hn,hj.2.2.2.2⟩
  have hb : ∀ j ∈ J, ((F j).card:ℝ) ≤ (10001*X)*δ := by
    intro j hj
    obtain ⟨hm,ht,hu⟩ := (mem_filter.mp hj).2
    obtain ⟨hp',hf',h'⟩ := hM (t j) hm
    apply (bill (G (t j)) (f (t j)) (t j) _ δ good hδ hp' ht hf' h' (F j) ?_).trans
    · gcongr
    · intro n hn
      obtain ⟨hn',hd⟩ := mem_filter.mp hn
      obtain ⟨hn'',hg⟩ := mem_filter.mp hn'
      exact ⟨(mem_filter.mp hn'').2,hg,hd⟩
  have hj : J.card ≤ 32016000000000 := (card_filter_le _ _).trans_eq (card_range _)
  have he : (X:ℝ) ≤ 3*S.card := by exact_mod_cast evenLower X hx'
  have hD : @Finset.filter ℕ (fun n => ¬ good n) (fun _ => Classical.propDecidable _) S = D := by
    unfold D
    congr 1
  dsimp only
  rw [hD]
  change (D.card:ℝ) ≤ ε*S.card
  calc
    _ ≤ ∑ j ∈ J, ((F j).card:ℝ) := by
      exact_mod_cast (card_le_card hs).trans card_biUnion_le
    _ ≤ ∑ _j ∈ J, (10001*X:ℝ)*δ := sum_le_sum hb
    _ = (J.card:ℝ) * (10001*X*δ) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 32016000000000 * (10001*X*δ) := by gcongr; exact_mod_cast hj
    _ = ε * X / 3 := by unfold δ; ring
    _ ≤ _ := by
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < 3), mul_assoc, mul_comm (S.card:ℝ)]
      exact mul_le_mul_of_nonneg_left he hε.le

end DenseQ
