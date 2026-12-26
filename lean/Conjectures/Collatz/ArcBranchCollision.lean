import Mathlib

theorem Conjectures.Collatz.ArcBranchCollision : (by
  classical
  exact (let seg := fun (n : ℕ) (x a : ℕ → ℕ) =>
      (∀ i ≤ n, x i % 2 = 1) ∧
      (∀ i < n, 0 < a i ∧ 2 ^ a i * x (i + 1) = 3 * x i + 1);
    ∀ (n k b m : ℕ) (x a : ℕ → ℕ → ℕ),
      (∀ i < k, seg n (x i) (a i) ∧ m ≤ x i 0 ∧ x i 0 < m + 2 ^ (n + 1) ∧
        (∑ j ∈ Finset.range n, (a i j - 1) / 2) ≤ b) →
      Set.InjOn (fun i => x i 0) (Set.Iio k) →
      (∀ i < k, ∀ l < k, x i n % (3 ^ n) = x l n % (3 ^ n)) →
      k ≤ Nat.choose (n + b) b)) := by
  classical
  intro seg n k b m x a good unique ends
  let e (i j : ℕ) := (a i j - 1) / 2
  let f (i r : ℕ) := r + ∑ j ∈ Finset.range (r+1), e i j
  let code (i : ℕ) := (Finset.range n).image (f i)
  have mono (i : ℕ) : StrictMono (f i) := by
    intro r s h
    exact Nat.add_lt_add_of_lt_of_le h
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ h.le)) (by intros;omega))
  have lands : ∀ i ∈ Finset.range k, code i ∈ (Finset.range (n+b)).powersetCard n := by
    intro i hi
    have h := (good i (Finset.mem_range.mp hi)).2.2.2
    refine Finset.mem_powersetCard.mpr ⟨?_,?_⟩
    · intro r hr
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hr
      have htn := Finset.mem_range.mp ht
      apply Finset.mem_range.mpr
      exact Nat.add_lt_add_of_lt_of_le htn
        ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono htn) (by intros;omega)).trans h)
    · unfold code
      rw [Finset.card_image_of_injective _ (mono i).injective,Finset.card_range]
  have decoded (i l : ℕ) (same : code i = code l) :
      ∀ r < n, e i r = e l r := by
    have word (r : ℕ) (hr : r < n) : f i r = f l r := by
      induction r using Nat.strong_induction_on with
      | ind r ih =>
        have dir (i l : ℕ) (h : code i = code l)
            (prev : ∀ j < r, f i j = f l j) : f l r ≤ f i r := by
          have z : f i r ∈ code l := by
            rw [← h]
            exact Finset.mem_image_of_mem (f i) (Finset.mem_range.mpr hr)
          obtain ⟨j,_,hj⟩ := Finset.mem_image.mp z
          have le : r ≤ j := by
            by_contra! lt
            have := (mono i) lt
            rw [prev j lt,hj] at this
            exact lt_irrefl _ this
          exact ((mono l).monotone le).trans hj.le
        have prev (j : ℕ) (hj : j < r) := ih j hj (by omega)
        exact le_antisymm (dir l i same.symm (fun j hj => (prev j hj).symm)) (dir i l same prev)
    intro r hr
    have h := word r hr
    unfold f at h
    rw [Finset.sum_range_succ, Finset.sum_range_succ] at h
    have before : ∑ j ∈ Finset.range r, e i j = ∑ j ∈ Finset.range r, e l j := by
      cases r with
      | zero => simp
      | succ r => exact Nat.add_left_cancel (word r (by omega))
    rw [before] at h
    exact Nat.add_left_cancel (Nat.add_left_cancel h)
  have separating (p q X Y u v : ℕ) (h : X ≡ Y [MOD 3])
      (h1 : 2^p * X = 3*u + 1) (h2 : 2^q * Y = 3*v + 1) : p ≠ q+1 := by
    rintro rfl
    have z := h.mul_left (2^(q+1))
    rw [h1, pow_succ',mul_assoc, h2] at z
    unfold Nat.ModEq at z
    omega
  have inject : Set.InjOn code (↑(Finset.range k) : Set ℕ) := by
    intro i hi l hl same
    have gi := Finset.mem_range.mp hi
    have gl := Finset.mem_range.mp hl
    obtain ⟨⟨pi,fi⟩,bi,ei,_⟩ := good i gi
    obtain ⟨⟨pl,fl⟩,bl,el,_⟩ := good l gl
    have back (t r : ℕ) (ht : r+t=n) :
        x i r ≡ x l r [MOD 3^r] ∧ x i r ≡ x l r [MOD 2^(t+1)] := by
      induction t generalizing r with
      | zero =>
        have h : r = n := by omega
        subst r
        refine ⟨ends i gi l gl, ?_⟩
        exact (pi n le_rfl).trans (pl n le_rfl).symm
      | succ t ih =>
        obtain ⟨z2,z3⟩ := ih (r+1) (by omega)
        have rlt : r < n := by omega
        obtain ⟨ai,ui⟩ := fi r rlt
        obtain ⟨al,ul⟩ := fl r rlt
        have eq := decoded i l same r rlt
        unfold e at eq
        have mod3 := z2.of_dvd (show 3 ∣ 3^(r+1) by rw [pow_succ']; exact dvd_mul_right _ _)
        have n1 := separating _ _ _ _ _ _ mod3 ui ul
        have n2 := separating _ _ _ _ _ _ mod3.symm ul ui
        have he : a i r = a l r := by omega
        rw [← he] at ul
        constructor
        · have h := z2.mul_left (2^a i r)
          rw [ui,ul,pow_succ' 3] at h
          exact Nat.ModEq.mul_left_cancel' (by decide : 3 ≠ 0) (Nat.ModEq.add_right_cancel' 1 h)
        · have h := z3.mul_left' (2^a i r)
          have dvd : 2^(t+1+1) ∣ 2^a i r * 2^(t+1) := by
            rw [← pow_add]
            exact pow_dvd_pow _ (by omega)
          have h' := h.of_dvd dvd
          rw [ui,ul] at h'
          have cop := (show Nat.Coprime 2 3 by decide).pow_left (t+1+1)
          exact Nat.ModEq.cancel_left_of_coprime cop (Nat.ModEq.add_right_cancel' 1 h')
    have h := (back n 0 (by omega)).2
    apply unique gi gl
    exact h.eq_of_abs_lt (by rw [abs_lt]; omega)
  have h := Finset.card_le_card_of_injOn code lands inject
  simpa only [Finset.card_range,Finset.card_powersetCard,Nat.choose_symm_add (a:=n) (b:=b)] using h
