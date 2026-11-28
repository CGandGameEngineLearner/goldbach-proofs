import Mathlib
import Conjectures.Cuts.Taskf7c18a375028fb1ff2783f5b

open Finset

namespace QuarticMatchingProduct

private noncomputable def cross {α : Type*} [DecidableEq α] (s : Finset α)
    (f g : α → ℤ) : Finset (α × α) :=
  (s ×ˢ s).filter fun z => f z.1 = g z.2

private noncomputable def fiber {α : Type*} [DecidableEq α] (s : Finset α)
    (f : α → ℤ) (k : ℤ) : Finset α := s.filter fun x => f x = k

private theorem cross_card {α : Type*} [DecidableEq α] (s : Finset α)
    (f g : α → ℤ) (keys : Finset ℤ) (hkeys : s.image f ⊆ keys) :
    (cross s f g).card = ∑ k ∈ keys, (fiber s f k).card * (fiber s g k).card := by
  have hall : (cross s f g).filter (fun z => f z.1 ∈ keys) = cross s f g := by
    apply filter_eq_self.mpr
    intro z hz
    exact hkeys (mem_image_of_mem _ (mem_product.mp (mem_filter.mp hz).1).1)
  rw [← sum_card_fiberwise_eq_card_filter (cross s f g) keys (fun z => f z.1)] at hall
  rw [← hall]
  apply sum_congr rfl
  intro k _
  have he : (cross s f g).filter (fun z => f z.1 = k) =
      fiber s f k ×ˢ fiber s g k := by
    ext z
    simp only [cross, fiber, mem_filter, mem_product]
    aesop
  rw [he, card_product]

private theorem cross_shift_le {α : Type*} [DecidableEq α] (s : Finset α)
    (f : α → ℤ) (c : ℤ) :
    (cross s f (fun x => f x + c)).card ≤ (cross s f f).card := by
  let g : α → ℤ := fun x => f x + c
  let keys := s.image f ∪ s.image g
  have hf : s.image f ⊆ keys := subset_union_left
  have hg : s.image g ⊆ keys := subset_union_right
  have hgg : cross s g g = cross s f f := by
    ext z
    simp [cross, g]
  have hterm (k : ℤ) :
      (2 : ℕ) * ((fiber s f k).card * (fiber s g k).card) ≤
        (fiber s f k).card * (fiber s f k).card +
        (fiber s g k).card * (fiber s g k).card := by
    have h : (2 : ℤ) * ((fiber s f k).card * (fiber s g k).card) ≤
        (fiber s f k).card * (fiber s f k).card +
        (fiber s g k).card * (fiber s g k).card := by
      nlinarith [sq_nonneg ((↑((fiber s f k).card) : ℤ) - ↑((fiber s g k).card))]
    exact_mod_cast h
  have hs := sum_le_sum (s := keys) fun k _ => hterm k
  simp only [← mul_sum, sum_add_distrib, ← cross_card s f g keys hf,
    ← cross_card s f f keys hf, ← cross_card s g g keys hg, hgg] at hs
  change (cross s f g).card ≤ (cross s f f).card
  omega

private noncomputable def polynomialPair (P : Polynomial ℤ) (A : Finset ℕ)
    (a : Fin 2 → ↥A) : ℤ := ∑ i, P.eval ((a i : ℕ) : ℤ)

private noncomputable def factorPairs (A : Finset ℕ) (m : ℕ) : Finset (ℕ × ℕ) :=
  (A ×ˢ A).filter fun p => p.1 * p.2 = m

private theorem factor_card (A : Finset ℕ) (m : ℕ) (hm : 0 < m) :
    (factorPairs A m).card ≤ m.divisors.card := by
  apply card_le_card_of_injOn Prod.fst
  · intro p hp
    have he : p.1 * p.2 = m := (mem_filter.mp hp).2
    exact Nat.mem_divisors.mpr ⟨⟨p.2, he.symm⟩, hm.ne'⟩
  · intro p hp q hq h
    have hp' : p.1 * p.2 = m := (mem_filter.mp hp).2
    have hq' : q.1 * q.2 = m := (mem_filter.mp hq).2
    change p.1 = q.1 at h
    have hp0 : 0 < p.1 := by
      by_contra! hh
      have he : p.1 = 0 := by omega
      simp [he, hm.ne'] at hp'
    apply Prod.ext h
    exact Nat.eq_of_mul_eq_mul_left hp0 (by rw [hp', h, hq'])

private noncomputable def total (P : Polynomial ℤ) (A : Finset ℕ) (a : Fin 4 → ↥A) : ℤ :=
  ∑ i, P.eval ((a i : ℕ) : ℤ)

private def front {A : Finset ℕ} (a : Fin 4 → ↥A) : ℕ × ℕ := (a 0, a 1)

private def tail {A : Finset ℕ} (a : Fin 4 → ↥A) : Fin 2 → ↥A := ![a 2, a 3]

private def pairProduct (p : ℕ × ℕ) : ℕ := p.1 * p.2

private def pairEval (P : Polynomial ℤ) (p : ℕ × ℕ) : ℤ :=
  P.eval (p.1 : ℤ) + P.eval (p.2 : ℤ)

private theorem total_split (P : Polynomial ℤ) (A : Finset ℕ) (a : Fin 4 → ↥A) :
    total P A a = pairEval P (front a) + polynomialPair P A (tail a) := by
  simp [total, pairEval, front, polynomialPair, tail, Fin.sum_univ_succ, Fin.sum_univ_two]
  <;> ring

private theorem front_tail_injective {A : Finset ℕ} {a b : Fin 4 → ↥A}
    (hfront : front a = front b) (htail : tail a = tail b) : a = b := by
  funext i
  fin_cases i
  · exact Subtype.ext (congrArg Prod.fst hfront)
  · exact Subtype.ext (congrArg Prod.snd hfront)
  · exact congrFun htail 0
  · exact congrFun htail 1

private noncomputable def fixed {A : Finset ℕ} (P : Polynomial ℤ)
    (i j k l : Fin 4) : Finset ((Fin 4 → ↥A) × (Fin 4 → ↥A)) :=
  univ.filter (fun z => total P A z.1 = total P A z.2 ∧
    (z.1 i : ℕ) * (z.1 j : ℕ) = (z.2 k : ℕ) * (z.2 l : ℕ))

private theorem fixed_canonical (A : Finset ℕ) (P : Polynomial ℤ) (D E : ℝ)
    (hD : ∀ p ∈ A ×ˢ A, ((factorPairs A (pairProduct p)).card : ℝ) ≤ D)
    (hE : ((cross univ (polynomialPair P A) (polynomialPair P A)).card : ℝ) ≤ E)
    (hE0 : 0 ≤ E) :
    ((fixed (A := A) P 0 1 0 1).card : ℝ) ≤ (A.card : ℝ)^2 * D * E := by
  let s := A ×ˢ A
  let candidates (p q : ℕ × ℕ) :=
    cross univ (polynomialPair P A) (fun a => polynomialPair P A a + (pairEval P q - pairEval P p))
  let dest := s.sigma fun p => (factorPairs A (pairProduct p)).sigma (candidates p)
  let map (z : (Fin 4 → ↥A) × (Fin 4 → ↥A)) :
      Σ _ : ℕ × ℕ, Σ _ : ℕ × ℕ, (Fin 2 → ↥A) × (Fin 2 → ↥A) :=
    ⟨front z.1, front z.2, tail z.1, tail z.2⟩
  have hmap : ∀ z ∈ fixed (A := A) P 0 1 0 1, map z ∈ dest := by
    intro z hz
    have h := (mem_filter.mp hz).2
    apply mem_sigma.mpr
    refine ⟨mem_product.mpr ⟨(z.1 0).property, (z.1 1).property⟩, mem_sigma.mpr ⟨?_, ?_⟩⟩
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨(z.2 0).property, (z.2 1).property⟩, h.2.symm⟩
    · apply mem_filter.mpr
      refine ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, ?_⟩
      have he := h.1
      simp only [total_split] at he
      change polynomialPair P A (tail z.1) =
        polynomialPair P A (tail z.2) + (pairEval P (front z.2) - pairEval P (front z.1))
      linarith only [he]
  have hi : Function.Injective map := by
    intro x y h
    have hl := congrArg (fun z : Σ _ : ℕ × ℕ, Σ _ : ℕ × ℕ, (Fin 2 → ↥A) × (Fin 2 → ↥A) => z.1) h
    have hr := congrArg (fun z : Σ _ : ℕ × ℕ, Σ _ : ℕ × ℕ, (Fin 2 → ↥A) × (Fin 2 → ↥A) => z.2.1) h
    have ht := congrArg (fun z : Σ _ : ℕ × ℕ, Σ _ : ℕ × ℕ, (Fin 2 → ↥A) × (Fin 2 → ↥A) => z.2.2) h
    exact Prod.ext (front_tail_injective hl (congrArg Prod.fst ht))
      (front_tail_injective hr (congrArg Prod.snd ht))
  have hcard := card_le_card_of_injOn map hmap hi.injOn
  calc
    ((fixed (A := A) P 0 1 0 1).card : ℝ) ≤ (dest.card : ℝ) := by exact_mod_cast hcard
    _ = ∑ p ∈ s, ∑ q ∈ factorPairs A (pairProduct p), ((candidates p q).card : ℝ) := by
      simp [dest, card_sigma]
    _ ≤ ∑ p ∈ s, D * E := by
      apply sum_le_sum
      intro p hp
      calc
        _ ≤ ∑ _q ∈ factorPairs A (pairProduct p), E := by
          apply sum_le_sum
          intro q _
          have h := cross_shift_le univ (polynomialPair P A) (pairEval P q - pairEval P p)
          have hc : ((candidates p q).card : ℝ) ≤
              ((cross univ (polynomialPair P A) (polynomialPair P A)).card : ℝ) := by
            exact_mod_cast h
          exact hc.trans hE
        _ = ((factorPairs A (pairProduct p)).card : ℝ) * E := by simp
        _ ≤ D * E := mul_le_mul_of_nonneg_right (hD p hp) hE0
    _ = (A.card : ℝ)^2 * D * E := by
      simp [s, card_product, pow_two, mul_assoc]

private theorem perm_pair (i j : Fin 4) (h : i ≠ j) :
    ∃ e : Equiv.Perm (Fin 4), e 0 = i ∧ e 1 = j := by
  let a := Equiv.swap (0 : Fin 4) i
  have ha : a 0 = i := Equiv.swap_apply_left _ _
  have h0 : a.symm j ≠ 0 := by
    intro hz
    have hh : a (a.symm j) = j := a.apply_symm_apply j
    rw [hz, ha] at hh
    exact h hh
  let b := Equiv.swap (1 : Fin 4) (a.symm j)
  have hb : b 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) (Ne.symm h0)
  have hb1 : b 1 = a.symm j := Equiv.swap_apply_left _ _
  refine ⟨b.trans a, ?_, ?_⟩
  · change a (b 0) = i
    rw [hb, ha]
  · change a (b 1) = j
    rw [hb1, a.apply_symm_apply]

private theorem fixed_le {A : Finset ℕ} (P : Polynomial ℤ) (i j k l : Fin 4)
    (hij : i ≠ j) (hkl : k ≠ l) :
    (fixed (A := A) P i j k l).card ≤ (fixed (A := A) P 0 1 0 1).card := by
  obtain ⟨e, he0, he1⟩ := perm_pair i j hij
  obtain ⟨f, hf0, hf1⟩ := perm_pair k l hkl
  let map (z : (Fin 4 → ↥A) × (Fin 4 → ↥A)) := (z.1 ∘ e, z.2 ∘ f)
  apply card_le_card_of_injOn map
  · intro z hz
    have h := (mem_filter.mp hz).2
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · have hsum (a : Fin 4 → ↥A) (g : Equiv.Perm (Fin 4)) :
          total P A (a ∘ g) = total P A a :=
        Equiv.sum_comp g (fun x => P.eval ((a x : ℕ) : ℤ))
      change total P A (z.1 ∘ e) = total P A (z.2 ∘ f)
      simp only [hsum]
      exact h.1
    · simpa [map, Function.comp_apply, he0, he1, hf0, hf1] using h.2
  · intro x _ y _ h
    apply Prod.ext
    · funext i
      obtain ⟨a, rfl⟩ := e.surjective i
      exact congrFun (congrArg Prod.fst h) a
    · funext i
      obtain ⟨a, rfl⟩ := f.surjective i
      exact congrFun (congrArg Prod.snd h) a

end QuarticMatchingProduct

open QuarticMatchingProduct

theorem Conjectures.Cuts.Task94f5a6b5fe8cb9d6e449f66a : (∀ (x1 : Polynomial ℤ),   x1.natDegree = (4 : ℕ) →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x10 : Fin (4 : ℕ)) => x8;                   ↑{x11 ∈ x10.product x10 | ∑ x12 : Fin (4 : ℕ), Polynomial.eval (↑(x11.1 x12)) x1 = ∑ x12 : Fin (4 : ℕ), Polynomial.eval (↑(x11.2 x12)) x1 ∧ (∀ (x12 x13 : Fin (4 : ℕ)), x11.1 x12 ≠ x11.2 x13) ∧ ∃ (x12 : Fin (4 : ℕ) × Fin (4 : ℕ)) (x13 : Fin (4 : ℕ) × Fin (4 : ℕ)), x12.1 ≠ x12.2 ∧ x13.1 ≠ x13.2 ∧ x11.1 x12.1 * x11.1 x12.2 = x11.2 x13.1 * x11.2 x13.2}.card ≤ x5 * ↑x6 ^ x3 * ↑x8.card ^ (4 : ℕ)) := by
  classical
  intro P hP ε hε
  obtain ⟨C₁, hC₁, hdiv⟩ := GoldbachPolynomialDivisors.divisor_bound
    (show 0 < ε / 4 by positivity)
  obtain ⟨C₂, hC₂, hpair⟩ := Conjectures.Cuts.Taskf7c18a375028fb1ff2783f5b
    P (by omega) (ε / 2) (by positivity)
  refine ⟨256 * C₁ * C₂, by positivity, ?_⟩
  intro M hM A hA ar
  let D := C₁ * (M : ℝ) ^ (ε / 2)
  let E := C₂ * (M : ℝ) ^ (ε / 2) * (A.card : ℝ)^2
  have hD (p : ℕ × ℕ) (hp : p ∈ A ×ˢ A) :
      ((factorPairs A (pairProduct p)).card : ℝ) ≤ D := by
    obtain ⟨ha, hb⟩ := mem_product.mp hp
    obtain ⟨ha1, haM⟩ := mem_Icc.mp (hA ha)
    obtain ⟨hb1, hbM⟩ := mem_Icc.mp (hA hb)
    have hpos : 0 < pairProduct p := by
      unfold pairProduct
      exact Nat.mul_pos ha1 hb1
    have hmul : pairProduct p ≤ M * M := Nat.mul_le_mul haM hbM
    have hreal : ((pairProduct p : ℕ) : ℝ) ≤ (M : ℝ) * M := by exact_mod_cast hmul
    calc
      _ ≤ ((pairProduct p).divisors.card : ℝ) := by exact_mod_cast factor_card A _ hpos
      _ ≤ C₁ * ((pairProduct p : ℕ) : ℝ) ^ (ε / 4) := hdiv _ hpos
      _ ≤ C₁ * ((M : ℝ) * M) ^ (ε / 4) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hreal (by positivity)) hC₁.le
      _ = D := by
        rw [Real.mul_rpow (by positivity : 0 ≤ (M : ℝ)) (by positivity), ← Real.rpow_add (by positivity)]
        congr 2
        ring
  have hE : ((cross univ (polynomialPair P A) (polynomialPair P A)).card : ℝ) ≤ E := by
    simpa [cross, polynomialPair, E] using hpair M hM A hA
  have hE0 : 0 ≤ E := by unfold E; positivity
  let choices : Finset ((Fin 4 × Fin 4) × (Fin 4 × Fin 4)) :=
    univ.filter fun u => u.1.1 ≠ u.1.2 ∧ u.2.1 ≠ u.2.2
  let family (u : (Fin 4 × Fin 4) × (Fin 4 × Fin 4)) :=
    fixed (A := A) P u.1.1 u.1.2 u.2.1 u.2.2
  let R := choices.biUnion family
  let src := (ar.product ar).filter fun z =>
    (∑ i : Fin 4, P.eval (z.1 i : ℤ)) = (∑ i : Fin 4, P.eval (z.2 i : ℤ)) ∧
    (∀ i j : Fin 4, z.1 i ≠ z.2 j) ∧
    ∃ u v : Fin 4 × Fin 4, u.1 ≠ u.2 ∧ v.1 ≠ v.2 ∧
      z.1 u.1 * z.1 u.2 = z.2 v.1 * z.2 v.2
  have lift (z : ↥src) :
      (∀ i, z.val.1 i ∈ A) ∧ (∀ i, z.val.2 i ∈ A) := by
    obtain ⟨hl, hr⟩ := mem_product.mp (mem_filter.mp z.property).1
    exact ⟨Fintype.mem_piFinset.mp hl, Fintype.mem_piFinset.mp hr⟩
  let map (z : ↥src) : (Fin 4 → ↥A) × (Fin 4 → ↥A) :=
    (fun i => ⟨z.val.1 i, (lift z).1 i⟩, fun i => ⟨z.val.2 i, (lift z).2 i⟩)
  have hmap (z : ↥src) (_ : z ∈ src.attach) : map z ∈ R := by
    have hz := (mem_filter.mp z.property).2
    obtain ⟨u,v,hu,hv,hmul⟩ := hz.2.2
    apply mem_biUnion.mpr
    refine ⟨(u,v), mem_filter.mpr ⟨mem_univ _, hu, hv⟩, ?_⟩
    exact mem_filter.mpr ⟨mem_univ _, hz.1, hmul⟩
  have hinj : Function.Injective map := by
    intro z w h
    apply Subtype.ext
    apply Prod.ext
    · funext i
      exact congrArg Subtype.val (congrFun (congrArg Prod.fst h) i)
    · funext i
      exact congrArg Subtype.val (congrFun (congrArg Prod.snd h) i)
  have hc : src.card ≤ R.card := by
    simpa using card_le_card_of_injOn map hmap hinj.injOn
  have hchoice : choices.card ≤ 256 := by
    change (univ.filter _).card ≤ _
    exact (card_filter_le _ _).trans (by simp [Fintype.card_prod])
  have hB : 0 ≤ (A.card : ℝ)^2 * D * E := by unfold D E; positivity
  calc
    (src.card : ℝ) ≤ (R.card : ℝ) := by exact_mod_cast hc
    _ ≤ ∑ u ∈ choices, ((family u).card : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ _ ∈ choices, (A.card : ℝ)^2 * D * E := by
      apply sum_le_sum
      intro u hu
      have h := (mem_filter.mp hu).2
      have hc := fixed_le (A := A) P _ _ _ _ h.1 h.2
      have hle : ((family u).card : ℝ) ≤ ((fixed (A := A) P 0 1 0 1).card : ℝ) := by
        exact_mod_cast hc
      exact hle.trans (fixed_canonical A P D E hD hE hE0)
    _ = (choices.card : ℝ) * ((A.card : ℝ)^2 * D * E) := by simp
    _ ≤ 256 * ((A.card : ℝ)^2 * D * E) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hchoice) hB
    _ = 256 * C₁ * C₂ * (M : ℝ)^ε * (A.card : ℝ)^4 := by
      have hp : (M : ℝ) ^ (ε/2) * (M : ℝ) ^ (ε/2) = (M : ℝ)^ε := by
        rw [← Real.rpow_add (by positivity), show ε / 2 + ε / 2 = ε by ring]
      dsimp [D, E]
      linear_combination (256 * C₁ * C₂ * (A.card : ℝ)^4) * hp

