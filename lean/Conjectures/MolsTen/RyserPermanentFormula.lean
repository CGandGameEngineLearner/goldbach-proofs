import Mathlib

theorem Conjectures.MolsTen.RyserPermanentFormula : ∀ (n : ℕ) (A : Fin n → Fin n → ℝ), (∑ σ : Equiv.Perm (Fin n), ∏ i, A i (σ i)) = (-1) ^ n * ∑ S ∈ Finset.univ.powerset, (-1) ^ S.card * ∏ i, ∑ j ∈ S, A i j := by
  intro n A
  classical
  have hpow : ∀ s : Finset (Fin n),
      ∑ t ∈ s.powerset, (-1 : ℝ) ^ t.card = if s = ∅ then 1 else 0 := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.powerset_insert]
      have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
        rw [Finset.disjoint_left]
        intro t ht ht2
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht2
        rw [Finset.mem_powerset] at ht
        exact ha (ht (Finset.mem_insert_self a u))
      rw [Finset.sum_union hdisj]
      have hinj : Set.InjOn (insert a) ((s.powerset : Finset (Finset (Fin n))) : Set (Finset (Fin n))) := by
        intro u hu v hv h
        rw [Finset.mem_coe, Finset.mem_powerset] at hu hv
        ext x
        by_cases hx : x = a
        · subst hx
          exact ⟨fun h' => absurd (hu h') ha, fun h' => absurd (hv h') ha⟩
        · have h2 : x ∈ insert a u ↔ x ∈ insert a v := by rw [h]
          simp [hx] at h2
          exact h2
      rw [Finset.sum_image (fun u hu v hv h => hinj (Finset.mem_coe.mpr hu) (Finset.mem_coe.mpr hv) h)]
      have hneg : ∑ t ∈ s.powerset, (-1 : ℝ) ^ (insert a t).card
          = -∑ t ∈ s.powerset, (-1 : ℝ) ^ t.card := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro t ht
        rw [Finset.mem_powerset] at ht
        rw [Finset.card_insert_of_notMem (fun h => ha (ht h)), pow_succ]
        ring
      rw [hneg, ih]
      by_cases hs : s = ∅
      · subst hs
        simp at ha ⊢
      · simp [hs, Finset.insert_ne_empty]
  have hinner : ∀ f : Fin n → Fin n,
      ∑ S ∈ Finset.univ.powerset,
          (-1 : ℝ) ^ S.card * ∏ i, (if f i ∈ S then A i (f i) else 0)
        = if Function.Bijective f then (-1 : ℝ) ^ n * ∏ i, A i (f i) else 0 := by
    intro f
    set R := Finset.univ.image f with hR
    have hprod : ∀ S : Finset (Fin n),
        (∏ i, (if f i ∈ S then A i (f i) else 0))
          = if R ⊆ S then ∏ i, A i (f i) else 0 := by
      intro S
      by_cases h : R ⊆ S
      · rw [if_pos h]
        apply Finset.prod_congr rfl
        intro i _
        rw [if_pos (h (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))]
      · rw [if_neg h]
        obtain ⟨y, hyR, hyS⟩ : ∃ y ∈ R, y ∉ S := by
          by_contra hc
          push_neg at hc
          exact h hc
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hyR
        exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hyS)
    have hfilter : ∑ S ∈ Finset.univ.powerset,
          (-1 : ℝ) ^ S.card * ∏ i, (if f i ∈ S then A i (f i) else 0)
        = (∑ S ∈ Finset.univ.powerset.filter (fun S => R ⊆ S),
            (-1 : ℝ) ^ S.card) * ∏ i, A i (f i) := by
      rw [Finset.sum_mul, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro S _
      rw [hprod S]
      by_cases h : R ⊆ S <;> simp [h]
    have himage : Finset.univ.powerset.filter (fun S => R ⊆ S)
        = (Rᶜ.powerset).image (fun T => R ∪ T) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
        true_and, Finset.mem_image]
      constructor
      · intro hRS
        exact ⟨S \ R, by
          intro x hx
          rw [Finset.mem_sdiff] at hx
          simp [hx.2], by
          rw [Finset.union_comm, Finset.sdiff_union_of_subset hRS]⟩
      · rintro ⟨T, -, rfl⟩
        exact Finset.subset_union_left
    have hsumfilter : ∑ S ∈ Finset.univ.powerset.filter (fun S => R ⊆ S),
          (-1 : ℝ) ^ S.card
        = if R = Finset.univ then (-1 : ℝ) ^ n else 0 := by
      rw [himage]
      have hinj : Set.InjOn (fun T => R ∪ T) ((Rᶜ.powerset : Finset (Finset (Fin n))) : Set (Finset (Fin n))) := by
        intro T hT U hU h
        change R ∪ T = R ∪ U at h
        rw [Finset.mem_coe, Finset.mem_powerset] at hT hU
        ext x
        by_cases hx : x ∈ R
        · have hxT : x ∉ T := fun h' => by
            have := hT h'
            simp at this
            exact this hx
          have hxU : x ∉ U := fun h' => by
            have := hU h'
            simp at this
            exact this hx
          simp [hxT, hxU]
        · have h2 : x ∈ R ∪ T ↔ x ∈ R ∪ U := by rw [h]
          simp [hx] at h2
          exact h2
      rw [Finset.sum_image (fun T hT U hU h => hinj (Finset.mem_coe.mpr hT) (Finset.mem_coe.mpr hU) h)]
      have hterm : ∀ T ∈ Rᶜ.powerset,
          (-1 : ℝ) ^ (R ∪ T).card = (-1 : ℝ) ^ R.card * (-1 : ℝ) ^ T.card := by
        intro T hT
        rw [Finset.mem_powerset] at hT
        have hdisj : Disjoint R T := by
          rw [Finset.disjoint_left]
          intro x hxR hxT
          have := hT hxT
          simp at this
          exact this hxR
        rw [Finset.card_union_of_disjoint hdisj, pow_add]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hpow Rᶜ]
      by_cases hR' : R = Finset.univ
      · have hcompl : Rᶜ = ∅ := by rw [hR']; simp
        rw [if_pos hcompl, if_pos hR']
        have hcard : R.card = n := by rw [hR']; simp
        rw [hcard, mul_one]
      · have hcompl : Rᶜ ≠ ∅ := by
          intro hc
          apply hR'
          ext x
          by_cases hx : x ∈ R
          · simp [hx]
          · have : x ∈ Rᶜ := by simp [hx]
            rw [hc] at this
            simp at this
        rw [if_neg hcompl, if_neg hR', mul_zero]
    rw [hfilter, hsumfilter]
    by_cases hb : Function.Bijective f
    · have hR' : R = Finset.univ := by
        rw [hR]
        exact Finset.image_univ_of_surjective hb.surjective
      rw [if_pos hR', if_pos hb]
    · have hR' : R ≠ Finset.univ := by
        intro hR'
        apply hb
        have hsurj : Function.Surjective f := by
          intro y
          have hy : y ∈ R := by rw [hR']; exact Finset.mem_univ y
          obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hy
          exact ⟨i, hi⟩
        exact Function.Surjective.bijective_of_finite hsurj
      rw [if_neg hR', if_neg hb, zero_mul]
  have hperm : (∑ σ : Equiv.Perm (Fin n), ∏ i, A i (σ i))
      = ∑ f : Fin n → Fin n,
          if Function.Bijective f then ∏ i, A i (f i) else 0 := by
    rw [← Finset.sum_filter]
    apply Finset.sum_bij (s := Finset.univ)
      (t := Finset.univ.filter Function.Bijective)
      (f := fun σ : Equiv.Perm (Fin n) => ∏ i, A i (σ i))
      (g := fun f : Fin n → Fin n => ∏ i, A i (f i))
      (fun σ _ => (σ : Fin n → Fin n))
    · intro σ _
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, σ.bijective⟩
    · intro σ _ τ _ h
      exact Equiv.ext (fun i => by
        have := congrFun h i
        exact this)
    · intro f hf
      rw [Finset.mem_filter] at hf
      exact ⟨Equiv.ofBijective f hf.2, Finset.mem_univ _, rfl⟩
    · intro σ _
      rfl
  rw [hperm]
  have hprodsum : ∀ S : Finset (Fin n),
      (∏ i, ∑ j ∈ S, A i j)
        = ∑ f : Fin n → Fin n, ∏ i, (if f i ∈ S then A i (f i) else 0) := by
    intro S
    have h := Fintype.prod_sum (fun i j => if j ∈ S then A i j else 0)
    rw [← h]
    apply Finset.prod_congr rfl
    intro i _
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  calc (∑ f : Fin n → Fin n,
          if Function.Bijective f then ∏ i, A i (f i) else 0)
      = ∑ f : Fin n → Fin n, (-1 : ℝ) ^ n *
          ∑ S ∈ Finset.univ.powerset,
            (-1 : ℝ) ^ S.card * ∏ i, (if f i ∈ S then A i (f i) else 0) := by
        apply Finset.sum_congr rfl
        intro f _
        rw [hinner f]
        by_cases hb : Function.Bijective f
        · rw [if_pos hb, if_pos hb]
          have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
            rw [← mul_pow]; norm_num
          rw [← mul_assoc, hsign, one_mul]
        · rw [if_neg hb, if_neg hb, mul_zero]
    _ = (-1 : ℝ) ^ n * ∑ S ∈ Finset.univ.powerset,
          (-1 : ℝ) ^ S.card * ∏ i, ∑ j ∈ S, A i j := by
        rw [Finset.mul_sum]
        have hswap : (∑ f : Fin n → Fin n, (-1 : ℝ) ^ n *
              ∑ S ∈ Finset.univ.powerset,
                (-1 : ℝ) ^ S.card * ∏ i, (if f i ∈ S then A i (f i) else 0))
            = ∑ S ∈ Finset.univ.powerset, ∑ f : Fin n → Fin n,
                (-1 : ℝ) ^ n * ((-1 : ℝ) ^ S.card *
                  ∏ i, (if f i ∈ S then A i (f i) else 0)) := by
          calc (∑ f : Fin n → Fin n, (-1 : ℝ) ^ n *
                  ∑ S ∈ Finset.univ.powerset,
                    (-1 : ℝ) ^ S.card * ∏ i, (if f i ∈ S then A i (f i) else 0))
              = ∑ f : Fin n → Fin n, ∑ S ∈ Finset.univ.powerset,
                  (-1 : ℝ) ^ n * ((-1 : ℝ) ^ S.card *
                    ∏ i, (if f i ∈ S then A i (f i) else 0)) := by
                apply Finset.sum_congr rfl
                intro f _
                rw [Finset.mul_sum]
            _ = ∑ S ∈ Finset.univ.powerset, ∑ f : Fin n → Fin n,
                  (-1 : ℝ) ^ n * ((-1 : ℝ) ^ S.card *
                    ∏ i, (if f i ∈ S then A i (f i) else 0)) :=
                Finset.sum_comm
        rw [hswap]
        apply Finset.sum_congr rfl
        intro S _
        rw [hprodsum S, Finset.mul_sum, Finset.mul_sum]
