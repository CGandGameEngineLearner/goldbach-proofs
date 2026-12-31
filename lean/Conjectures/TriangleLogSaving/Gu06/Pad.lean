import Conjectures.TriangleLogSaving.Gu06.Defs

open Finset
namespace RoughH

private lemma pickPad {α : Type} [Nonempty α] (s : Finset α) (f : α → ℕ)
    (D : Finset ℕ) (h : D ⊆ s.image f) :
    ∃ g : ℕ → α, ∀ i ∈ D, g i ∈ s ∧ f (g i) = i := by
  classical
  have h' : ∀ i : ℕ, ∃ a : α, i ∈ D → a ∈ s ∧ f a = i := by
    intro i
    by_cases hi : i ∈ D
    · obtain ⟨a, ha, he⟩ := mem_image.mp (h hi)
      exact ⟨a, fun _ => ⟨ha, he⟩⟩
    · exact ⟨Classical.arbitrary _, fun hi' => (hi hi').elim⟩
  choose g hg using h'
  exact ⟨g, hg⟩

private lemma roomPad (s t : Finset ℕ) (a : ℕ) (h : a + t.card ≤ s.card) :
    ∃ e ⊆ s \ t, e.card = a := by
  apply exists_subset_card_eq
  have := card_le_card (subset_union_left (s₁ := s) (s₂ := t))
  have := card_sdiff_add_card s t
  omega

private lemma injPad {m : ℕ} {D : Finset ℕ} {f : ℕ → ℕ}
    (h : ∀ i ∈ D, f i % m = i) : Set.InjOn f D := by
  intro i hi j hj he
  exact (h i hi).symm.trans ((congrArg (· % m) he).trans (h j hj))

private lemma legalPad {n m q : ℕ} {D : Finset ℕ} {f : ℕ → ℕ}
    (hq : (n:ℝ) ≤ 10*Real.log n*q) (hl : Real.log n*q ≤ (n:ℝ))
    (hd : D.card = q) (h : ∀ i ∈ D, f i % m = i) : legal n m (D.image f) := by
  unfold legal
  rw [card_image_of_injOn (injPad h), hd]
  refine ⟨hq, hl, ?_⟩
  intro x hx y hy he
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
  rw [h i hi, h j hj] at he
  rw [he]

private lemma padZero {n m : ℕ} (hm : 0 < m) {D E : Finset ℕ} {f g : ℕ → ℕ}
    (hf : ∀ i ∈ D, f i % m = i) (hg : ∀ i ∈ E, g i % m = i)
    (h : ∀ i ∈ D, i ∈ E → f i % (2*m) = g i % (2*m) ∧
      (f i = g i ∨ n < 8*(g i - f i)))
    (j : ℤ) (hj : Odd j ∨ (j ≠ 0 ∧ 8*j.natAbs*m ≤ n)) :
    tally (D.image f) (E.image g) (j*m) = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  rintro ⟨x,y⟩ hp
  obtain ⟨hp, he⟩ := mem_filter.mp hp
  obtain ⟨hx, hy⟩ := mem_product.mp hp
  change (y:ℤ) - x = j*m at he
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
  obtain ⟨r, hr, rfl⟩ := mem_image.mp hy
  have eq : f i % m = g r % m := by
    apply Int.ofNat_inj.mp
    rw [Int.natCast_mod, Int.natCast_mod, show (g r : ℤ) = f i + j*m by omega,
      Int.add_mul_emod_self_right]
  rw [hf i hi, hg r hr] at eq
  subst r
  obtain ⟨hh, ht⟩ := h i hi hr
  rcases hj with ⟨z,hz⟩ | ⟨hne, hle⟩
  · have hd : (2:ℤ)*m ∣ (g i:ℤ)-f i := by
      have hh' : (f i : ℤ) ≡ (g i : ℤ) [ZMOD ↑(2*m : ℕ)] :=
        Int.natCast_modEq_iff.mpr hh
      simpa using Int.modEq_iff_dvd.mp hh'
    rw [he] at hd
    obtain ⟨w, hw⟩ := hd
    have : j = 2*w := mul_right_cancel₀ (by positivity : (m:ℤ) ≠ 0)
      (hw.trans (by ring))
    omega
  · rcases ht with ht | ht
    · rw [ht, sub_self] at he
      exact mul_ne_zero hne (by positivity) he.symm
    · have hab := congrArg Int.natAbs he
      rw [Int.natAbs_mul, Int.natAbs_natCast] at hab
      rw [mul_assoc, ← hab] at hle
      omega

theorem pad (n m k q : ℕ) (hm : 0 < m) (l : ℝ)
    (hq : (n:ℝ) ≤ 10*Real.log n*q) (hl : Real.log n*q ≤ (n:ℝ)) (hk : k ≤ q)
    (A : Finset (ℕ × ℕ)) (U V : Finset ℕ)
    (ha : ∀ a ∈ A, a.1 ∈ zone n ∧ a.2 ∈ zone n ∧ l < Real.log a.1.minFac ∧
      l < Real.log (n-a.1).minFac ∧ l < Real.log (n-a.2).minFac ∧
      a.1 % (2*m) = a.2 % (2*m) ∧ a.1 < a.2 ∧ n < 8*(a.2-a.1))
    (hu : U ⊆ zone n ∧ ∀ x ∈ U, l < Real.log x.minFac)
    (hv : thick l n V)
    (hA : k ≤ (A.image fun a => a.1 % m).card)
    (hU : 2*q ≤ (U.image fun x => x % m).card)
    (hV : 2*q ≤ (V.image fun x => x % m).card) :
    ∃ X S T : Finset ℕ, config n m l X S T ∧ k ≤ (X ∩ T).card := by
  obtain ⟨D, hd, cd⟩ := exists_subset_card_eq hA
  obtain ⟨E, he, ce⟩ := roomPad (U.image fun x => x % m) D (q-k) (by omega)
  have de : Disjoint D E := disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp (he hj)).2 hi
  have cde : (D ∪ E).card = q := by rw [card_union_of_disjoint de]; omega
  obtain ⟨F, hf, cf⟩ := roomPad (V.image fun x => x % m) (D ∪ E) (q-k) (by omega)
  have df : Disjoint D F := disjoint_left.mpr fun _ hi hj =>
    (mem_sdiff.mp (hf hj)).2 (mem_union_left _ hi)
  have cdf : (D ∪ F).card = q := by rw [card_union_of_disjoint df]; omega
  obtain ⟨a, pa⟩ := pickPad A (fun x => x.1 % m) D hd
  obtain ⟨u, pu⟩ := pickPad U (fun x => x % m) E fun _ hi => (mem_sdiff.mp (he hi)).1
  obtain ⟨v, pv⟩ := pickPad V (fun x => x % m) F fun _ hi => (mem_sdiff.mp (hf hi)).1
  let x := fun i => if i ∈ D then (a i).1 else u i
  let s := fun i => if i ∈ D then (a i).2 else v i
  let t := fun i => if i ∈ D then (a i).1 else v i
  have px : ∀ i ∈ D ∪ E, x i % m = i ∧ x i ∈ zone n ∧ l < Real.log (x i).minFac := by
    intro i hi
    by_cases h : i ∈ D
    · simp only [x, ite_eq_left h]
      have b := ha _ (pa i h).1
      exact ⟨(pa i h).2, b.1, b.2.2.1⟩
    · simp only [x, ite_eq_right h]
      obtain ⟨b, c⟩ := pu i ((mem_union.mp hi).resolve_left h)
      exact ⟨c, hu.1 b, hu.2 _ b⟩
  have py : ∀ i ∈ D ∪ F, t i % m = i ∧ s i % m = i ∧
      s i % (2*m) = t i % (2*m) ∧ s i ∈ zone n ∧ t i ∈ zone n ∧
      l < Real.log (n-s i).minFac ∧ l < Real.log (n-t i).minFac := by
    intro i hi
    by_cases h : i ∈ D
    · simp only [s, t, ite_eq_left h]
      obtain ⟨b,c,_,d,e,r,_⟩ := ha _ (pa i h).1
      have r' := congrArg (· % m) r
      simp only [Nat.mod_mod_of_dvd _ (dvd_mul_left m 2)] at r'
      exact ⟨(pa i h).2, r'.symm.trans (pa i h).2, r.symm, c,b,e,d⟩
    · simp only [s, t, ite_eq_right h]
      obtain ⟨b, c⟩ := pv i ((mem_union.mp hi).resolve_left h)
      exact ⟨c,c,trivial,hv.1 b,hv.1 b,hv.2 _ b,hv.2 _ b⟩
  have rx := fun i hi => (px i hi).1
  have rs := fun i hi => (py i hi).2.1
  have rt := fun i hi => (py i hi).1
  have both : ∀ i ∈ D ∪ E, i ∈ D ∪ F → i ∈ D := by
    intro i hi hj
    exact (mem_union.mp hj).resolve_right fun h => (mem_sdiff.mp (hf h)).2 hi
  refine ⟨(D ∪ E).image x, (D ∪ F).image s, (D ∪ F).image t, ?_, ?_⟩
  · refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, legalPad hq hl cde rx, legalPad hq hl cdf rs,
      legalPad hq hl cdf rt, ?_, ?_, ?_⟩
    · intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      exact (px i hi).2.1
    · intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      exact (px i hi).2.2
    · intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      exact (py i hi).2.2.2.1
    · intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      exact (py i hi).2.2.2.2.2.1
    · intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      exact (py i hi).2.2.2.2.1
    · intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      exact (py i hi).2.2.2.2.2.2
    · intro j _
      rw [filter_image, filter_image, card_image_of_injOn ((injPad rs).mono
        (show (↑(filter _ (D ∪ F)) : Set ℕ) ⊆ ↑(D ∪ F) from fun _ h => (mem_filter.mp h).1)),
        card_image_of_injOn ((injPad rt).mono (fun _ h => (mem_filter.mp h).1))]
      congr 1
      apply filter_congr
      intro i hi
      rw [(py i hi).2.2.1]
    · intro j hj
      refine (padZero hm rx rs ?_ j hj).trans (padZero hm rx rt ?_ j hj).symm
      · intro i hi hj'
        have h := both i hi hj'
        have b := ha _ (pa i h).1
        simp only [x,s,ite_eq_left h]
        exact ⟨b.2.2.2.2.2.1, Or.inr b.2.2.2.2.2.2.2⟩
      · intro i hi hj'
        simp [x,t,both i hi hj']
    · apply disjoint_left.mpr
      intro z hx hs
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      obtain ⟨j,hj,h⟩ := mem_image.mp hs
      have eq : j = i := (rs j hj).symm.trans ((congrArg (· % m) h).trans (rx i hi))
      subst j
      have b := both i hi hj
      simp only [s,x,ite_eq_left b] at h
      exact (ha _ (pa i b).1).2.2.2.2.2.2.1.ne h.symm
  · have sub : D.image x ⊆ (D ∪ E).image x ∩ (D ∪ F).image t := by
      intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      exact mem_inter.mpr ⟨mem_image_of_mem _ (mem_union_left _ hi),
        mem_image.mpr ⟨i, mem_union_left _ hi, by simp [x,t,hi]⟩⟩
    have hh := card_le_card sub
    rw [card_image_of_injOn (injPad (m := m) fun i hi => rx i (mem_union_left _ hi)), cd] at hh
    exact hh

end RoughH
