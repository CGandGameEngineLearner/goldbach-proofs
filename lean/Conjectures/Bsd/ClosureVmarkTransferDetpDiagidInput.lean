import Mathlib
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureVmarkTransferDetpDiagidInput : (∀ {s t : Finset ℕ} {A : Conjectures.Bsd.SeedC03.HMat ℕ}, s ⊆ t → (Conjectures.Bsd.SeedC04.WallDom.rat s).Valid A → ((Conjectures.Bsd.SeedC03.HMat.diagId (t \ s) + A).restr t).detP = ((Conjectures.Bsd.SeedC03.HMat.diagId (t \ s)).restr (t \ s)).detP * (A.restr s).detP) := by
  intro s t A hst hA
  have detp_diagid : (∀ {s t : Finset ℕ} {A : Conjectures.Bsd.SeedC03.HMat ℕ}, s ⊆ t → A.On s → ((Conjectures.Bsd.SeedC03.HMat.diagId (t \ s) + A).restr t).detP = (A.restr s).detP) := by
    intro s t A hst ha
    have diagId_mul_apply : ∀ {κ : Type} (u : Finset ℕ) (A : Conjectures.Bsd.SeedC03.QMat ℕ κ)
        (i : ℕ) (j : κ), (Conjectures.Bsd.SeedC03.QMat.diagId u * A).toMatrix i j =
        if i ∈ u then A.toMatrix i j else 0 := by
      intro κ u A i j
      rw [Conjectures.Bsd.SeedC03.QMat.mul_apply]
      by_cases hi : i ∈ u
      · rw [if_pos hi, finsum_eq_single _ i (fun k hk => by
          simp [Conjectures.Bsd.SeedC03.QMat.diagId_apply, hk.symm])]
        simp [Conjectures.Bsd.SeedC03.QMat.diagId_apply, hi]
      · rw [if_neg hi]
        apply finsum_eq_zero_of_forall_eq_zero
        intro k
        by_cases h : i ∈ u ∧ i = k
        · exact absurd h.1 hi
        · simp [Conjectures.Bsd.SeedC03.QMat.diagId_apply, h]
    have mul_diagId_apply : ∀ {κ : Type} (A : Conjectures.Bsd.SeedC03.QMat κ ℕ) (u : Finset ℕ)
        (i : κ) (j : ℕ), (A * Conjectures.Bsd.SeedC03.QMat.diagId u).toMatrix i j =
        if j ∈ u then A.toMatrix i j else 0 := by
      intro κ A u i j
      rw [Conjectures.Bsd.SeedC03.QMat.mul_apply]
      by_cases hj : j ∈ u
      · rw [if_pos hj, finsum_eq_single _ j (fun k hk => by
          simp [Conjectures.Bsd.SeedC03.QMat.diagId_apply, hk])]
        simp [Conjectures.Bsd.SeedC03.QMat.diagId_apply, hj]
      · rw [if_neg hj]
        apply finsum_eq_zero_of_forall_eq_zero
        intro k
        by_cases h : k ∈ u ∧ k = j
        · exact absurd (h.2 ▸ h.1) hj
        · simp [Conjectures.Bsd.SeedC03.QMat.diagId_apply, h]
    have adj_diagId : ∀ (u : Finset ℕ), (Conjectures.Bsd.SeedC03.QMat.diagId u).adj = Conjectures.Bsd.SeedC03.QMat.diagId u := by
      intro u
      apply Conjectures.Bsd.SeedC03.QMat.ext
      intro i j
      rw [Conjectures.Bsd.SeedC03.QMat.adj_apply, Conjectures.Bsd.SeedC03.QMat.diagId_apply,
        Conjectures.Bsd.SeedC03.QMat.diagId_apply]
      by_cases h : i = j
      · subst j; split <;> simp
      · simp [h, Ne.symm h]
    have quad_trunc : ∀ {s : Finset ℕ} {A : Conjectures.Bsd.SeedC03.HMat ℕ} (x : Conjectures.Bsd.SeedC03.QCol ℕ),
        A.On s → A.quad x = A.quad (Conjectures.Bsd.SeedC03.QMat.diagId s * x) := by
      intro s A x hA
      have h1 : Conjectures.Bsd.SeedC03.QMat.diagId s * A.mat = A.mat := by
        apply Conjectures.Bsd.SeedC03.QMat.ext
        intro i j
        rw [diagId_mul_apply]
        by_cases hi : i ∈ s
        · simp [hi]
        · simp only [hi, if_false]
          by_contra hne
          exact hi (hA.1 (fun h => hne h.symm))
      have h2 : A.mat * Conjectures.Bsd.SeedC03.QMat.diagId s = A.mat := by
        apply Conjectures.Bsd.SeedC03.QMat.ext
        intro i j
        rw [mul_diagId_apply]
        by_cases hj : j ∈ s
        · simp [hj]
        · simp only [hj, if_false]
          by_contra hne
          exact hj (hA.2 (fun h => hne h.symm))
      simp only [Conjectures.Bsd.SeedC03.HMat.quad, Conjectures.Bsd.SeedC03.QMat.adj_mul,
        adj_diagId]
      conv_lhs => rw [← h1, ← h2]
      simp only [Conjectures.Bsd.SeedC03.QMat.mul_assoc]
    have posdef_union : ∀ {s t : Finset ℕ} {A B' : Conjectures.Bsd.SeedC03.HMat ℕ},
        A.PosDefOn s → B'.PosDefOn t → A.On s → B'.On t →
        (A + B').PosDefOn (s ∪ t) := by
      intro s t A B' ha hb has hbt x hx hx0
      rw [Conjectures.Bsd.SeedC03.HMat.add_quad, quad_trunc x has, quad_trunc x hbt]
      have hrows : ∀ (u : Finset ℕ), (Conjectures.Bsd.SeedC03.QMat.diagId u * x).Rows u := by
        intro u i j hij
        by_contra hi
        apply hij
        rw [diagId_mul_apply]
        simp [hi]
      have hnn : ∀ {u : Finset ℕ} {C : Conjectures.Bsd.SeedC03.HMat ℕ}, C.PosDefOn u →
          0 ≤ C.quad (Conjectures.Bsd.SeedC03.QMat.diagId u * x) := by
        intro u C hC
        by_cases hy : Conjectures.Bsd.SeedC03.QMat.diagId u * x = 0
        · rw [hy]; simp
        · exact (hC (hrows u) hy).le
      have hpos : 0 < A.quad (Conjectures.Bsd.SeedC03.QMat.diagId s * x) ∨
          0 < B'.quad (Conjectures.Bsd.SeedC03.QMat.diagId t * x) := by
        by_cases hy : Conjectures.Bsd.SeedC03.QMat.diagId s * x = 0
        · right
          apply hb (hrows t)
          intro hz
          apply hx0
          apply Conjectures.Bsd.SeedC03.QMat.ext
          intro i j
          cases j
          by_cases hi : i ∈ s
          · have := congrFun (congrFun (congrArg Conjectures.Bsd.SeedC03.QMat.toMatrix hy) i) ()
            simp only [diagId_mul_apply, hi, if_true] at this
            simpa using this
          · by_cases hit : i ∈ t
            · have := congrFun (congrFun (congrArg Conjectures.Bsd.SeedC03.QMat.toMatrix hz) i) ()
              simp only [diagId_mul_apply, hit, if_true] at this
              simpa using this
            · by_contra hne
              exact absurd (hx hne) (by simp [hi, hit])
        · exact Or.inl (ha (hrows s) hy)
      rcases hpos with h | h
      · exact add_pos_of_pos_of_nonneg h (hnn hb)
      · exact add_pos_of_nonneg_of_pos (hnn ha) h
    have select_mul_apply : ∀ {κ γ : Type} [Finite κ] (f : κ → ℕ)
        (A : Conjectures.Bsd.SeedC03.QMat ℕ γ) (i : κ) (j : γ),
        (Conjectures.Bsd.SeedC03.QMat.select f * A) i j = A (f i) j := by
      intro κ γ _ f A i j
      rw [Conjectures.Bsd.SeedC03.QMat.mul_apply,
        finsum_eq_single _ (f i) (fun k hk => by
          simp [Conjectures.Bsd.SeedC03.QMat.select_apply,
            show ¬ f i = k from fun h => hk h.symm])]
      simp [Conjectures.Bsd.SeedC03.QMat.select_apply]
    have mul_adj_select_apply : ∀ {κ γ : Type} [Finite κ] (f : κ → ℕ)
        (A : Conjectures.Bsd.SeedC03.QMat γ ℕ) (i : γ) (j : κ),
        (A * (Conjectures.Bsd.SeedC03.QMat.select f).adj) i j = A i (f j) := by
      intro κ γ _ f A i j
      rw [Conjectures.Bsd.SeedC03.QMat.mul_apply,
        finsum_eq_single _ (f j) (fun k hk => by
          simp [Conjectures.Bsd.SeedC03.QMat.adj_apply, Conjectures.Bsd.SeedC03.QMat.select_apply,
            show ¬ f j = k from fun h => hk h.symm])]
      simp [Conjectures.Bsd.SeedC03.QMat.adj_apply, Conjectures.Bsd.SeedC03.QMat.select_apply]
    have select_mul_adj_one : ∀ {κ : Type} [Finite κ] {f : κ → ℕ},
        Function.Injective f →
        Conjectures.Bsd.SeedC03.QMat.select f * (Conjectures.Bsd.SeedC03.QMat.select f).adj = 1 := by
      intro κ _ f hf
      classical
      apply Conjectures.Bsd.SeedC03.QMat.ext
      intro i j
      rw [Conjectures.Bsd.SeedC03.QMat.mul_apply,
        finsum_eq_single _ (f i) (fun k hk => by
          simp [Conjectures.Bsd.SeedC03.QMat.select_apply,
            show ¬ f i = k from fun h => hk h.symm])]
      rw [Conjectures.Bsd.SeedC03.QMat.one_apply]
      by_cases hij : i = j
      · subst hij
        simp [Conjectures.Bsd.SeedC03.QMat.select_apply, Conjectures.Bsd.SeedC03.QMat.adj_apply]
      · simp [Conjectures.Bsd.SeedC03.QMat.select_apply, Conjectures.Bsd.SeedC03.QMat.adj_apply, hij,
          show f j ≠ f i from fun h => hij (hf h).symm]
    have adj_select_mul_diag : ∀ (u : Finset ℕ),
        (Conjectures.Bsd.SeedC03.QMat.select (Subtype.val : u → ℕ)).adj *
          Conjectures.Bsd.SeedC03.QMat.select (Subtype.val : u → ℕ) =
          Conjectures.Bsd.SeedC03.QMat.diagId u := by
      intro u
      apply Conjectures.Bsd.SeedC03.QMat.ext
      intro i j
      rw [Conjectures.Bsd.SeedC03.QMat.mul_apply, Conjectures.Bsd.SeedC03.QMat.diagId_apply]
      by_cases hi : i ∈ u
      · rw [finsum_eq_single _ (⟨i, hi⟩ : u) (fun k hk => by
          simp [Conjectures.Bsd.SeedC03.QMat.adj_apply, Conjectures.Bsd.SeedC03.QMat.select_apply,
            show ¬ k.val = i from fun h => hk (Subtype.ext h)])]
        simp [Conjectures.Bsd.SeedC03.QMat.adj_apply, Conjectures.Bsd.SeedC03.QMat.select_apply, hi]
      · rw [if_neg (fun h => hi h.1)]
        apply finsum_eq_zero_of_forall_eq_zero
        intro k
        simp [Conjectures.Bsd.SeedC03.QMat.adj_apply, Conjectures.Bsd.SeedC03.QMat.select_apply,
          show ¬ k.val = i from fun h => hi (h ▸ k.property)]
    have restr_mat : ∀ (C : Conjectures.Bsd.SeedC03.HMat ℕ) (u : Finset ℕ),
        (C.restr u).mat = Conjectures.Bsd.SeedC03.QMat.select (Subtype.val : u → ℕ) * C.mat *
          (Conjectures.Bsd.SeedC03.QMat.select (Subtype.val : u → ℕ)).adj :=
      fun C u => rfl
    have restr_apply : ∀ (C : Conjectures.Bsd.SeedC03.HMat ℕ) (u : Finset ℕ) (i j : u),
        C.restr u i j = C i.val j.val := by
      intro C u i j
      show (Conjectures.Bsd.SeedC03.QMat.select (Subtype.val : u → ℕ) * C.mat *
        (Conjectures.Bsd.SeedC03.QMat.select (Subtype.val : u → ℕ)).adj) i j = C i.val j.val
      rw [mul_adj_select_apply, select_mul_apply]
    have add_apply : ∀ (A B' : Conjectures.Bsd.SeedC03.HMat ℕ) (i j : ℕ),
        (A + B') i j = A i j + B' i j := by
      intro A B' i j
      show (A.mat + B'.mat) i j = A i j + B' i j
      rw [Conjectures.Bsd.SeedC03.QMat.add_apply]
    have quad_restr_embed : ∀ (C : Conjectures.Bsd.SeedC03.HMat ℕ) (u : Finset ℕ)
        (y : Conjectures.Bsd.SeedC03.QCol u),
        (C.restr u).quad y =
          C.quad ((Conjectures.Bsd.SeedC03.QMat.select (Subtype.val : u → ℕ)).adj * y) := by
      intro C u y
      simp only [Conjectures.Bsd.SeedC03.HMat.quad, restr_mat, Conjectures.Bsd.SeedC03.QMat.adj_mul,
        Conjectures.Bsd.SeedC03.QMat.adj_adj, ← Conjectures.Bsd.SeedC03.QMat.mul_assoc]
    have embed_select_rows : ∀ (u : Finset ℕ) (x : Conjectures.Bsd.SeedC03.QCol ℕ),
        x.Rows u →
        (Conjectures.Bsd.SeedC03.QMat.select (Subtype.val : u → ℕ)).adj *
          (Conjectures.Bsd.SeedC03.QMat.select (Subtype.val : u → ℕ) * x) = x := by
      intro u x hx
      rw [← Conjectures.Bsd.SeedC03.QMat.mul_assoc, adj_select_mul_diag]
      apply Conjectures.Bsd.SeedC03.QMat.ext
      intro i j
      cases j
      rw [diagId_mul_apply]
      by_cases hi : i ∈ u
      · simp [hi]
      · simp only [hi, if_false]
        by_contra hne
        exact hi (hx (fun h => hne h.symm))
    have quad_rows_restr : ∀ (C : Conjectures.Bsd.SeedC03.HMat ℕ) (u : Finset ℕ)
        (x : Conjectures.Bsd.SeedC03.QCol ℕ), x.Rows u →
        C.quad x = (C.restr u).quad
          (Conjectures.Bsd.SeedC03.QMat.select (Subtype.val : u → ℕ) * x) := by
      intro C u x hx
      rw [quad_restr_embed, embed_select_rows u x hx]
    have embed_rows : ∀ (u : Finset ℕ) (y : Conjectures.Bsd.SeedC03.QCol u),
        ((Conjectures.Bsd.SeedC03.QMat.select (Subtype.val : u → ℕ)).adj * y).Rows u := by
      intro u y i j hij
      by_contra hi
      apply hij
      rw [Conjectures.Bsd.SeedC03.QMat.mul_apply]
      apply finsum_eq_zero_of_forall_eq_zero
      intro k
      simp [Conjectures.Bsd.SeedC03.QMat.adj_apply, Conjectures.Bsd.SeedC03.QMat.select_apply,
        show ¬ k.val = i from fun h => hi (h ▸ k.property)]
    have restr_posdef_iff : ∀ (C : Conjectures.Bsd.SeedC03.HMat ℕ) (u : Finset ℕ),
        (C.restr u).PosDef ↔ C.PosDefOn u := by
      intro C u
      constructor
      · intro h x hx hx0
        rw [quad_rows_restr C u x hx]
        apply h
        intro hsel
        apply hx0
        rw [← embed_select_rows u x hx, hsel, Conjectures.Bsd.SeedC03.QMat.mul_zero]
      · intro h y hy
        rw [quad_restr_embed]
        apply h (embed_rows u y)
        intro hem
        apply hy
        have h1 : Conjectures.Bsd.SeedC03.QMat.select (Subtype.val : u → ℕ) *
            ((Conjectures.Bsd.SeedC03.QMat.select (Subtype.val : u → ℕ)).adj * y) = y := by
          rw [← Conjectures.Bsd.SeedC03.QMat.mul_assoc,
            select_mul_adj_one Subtype.val_injective,
            Conjectures.Bsd.SeedC03.QMat.one_mul]
        rw [hem, Conjectures.Bsd.SeedC03.QMat.mul_zero] at h1
        exact h1.symm
    have posdef_union_iff : ∀ {s t : Finset ℕ} {A B' : Conjectures.Bsd.SeedC03.HMat ℕ},
        A.On s → B'.On t → Disjoint s t →
        ((A + B').PosDefOn (s ∪ t) ↔ A.PosDefOn s ∧ B'.PosDefOn t) := by
      intro s t A B' ha hb hd
      constructor
      · intro h
        constructor
        · intro x hx hx0
          have hquad : (A + B').quad x = A.quad x := by
            rw [Conjectures.Bsd.SeedC03.HMat.add_quad, quad_trunc x hb]
            have hz : Conjectures.Bsd.SeedC03.QMat.diagId t * x = 0 := by
              apply Conjectures.Bsd.SeedC03.QMat.ext
              intro i j
              cases j
              rw [diagId_mul_apply]
              by_cases hi : i ∈ t
              · simp only [hi, if_true]
                by_contra hne
                exact (Finset.disjoint_left.mp hd (hx hne)) hi
              · simp [hi]
            rw [hz]
            simp
          rw [← hquad]
          exact h (fun {i j} hij => Finset.mem_union_left t (hx hij)) hx0
        · intro x hx hx0
          have hquad : (A + B').quad x = B'.quad x := by
            rw [Conjectures.Bsd.SeedC03.HMat.add_quad, quad_trunc x ha]
            have hz : Conjectures.Bsd.SeedC03.QMat.diagId s * x = 0 := by
              apply Conjectures.Bsd.SeedC03.QMat.ext
              intro i j
              cases j
              rw [diagId_mul_apply]
              by_cases hi : i ∈ s
              · simp only [hi, if_true]
                by_contra hne
                exact (Finset.disjoint_left.mp hd.symm (hx hne)) hi
              · simp [hi]
            rw [hz]
            simp
          rw [← hquad]
          exact h (fun {i j} hij => Finset.mem_union_right s (hx hij)) hx0
      · rintro ⟨hA, hB⟩
        exact posdef_union hA hB ha hb
    have finsum_union : ∀ {s t : Finset ℕ}, Disjoint s t →
        ∀ f : ↥(s ∪ t) → Quaternion ℝ,
        ∑ᶠ k, f k =
          (∑ᶠ k : s, f ⟨k.val, Finset.mem_union_left t k.property⟩) +
          (∑ᶠ k : t, f ⟨k.val, Finset.mem_union_right s k.property⟩) := by
      intro s t hd f
      rw [finsum_eq_sum_of_support_subset _ (fun k _ => Finset.mem_univ k),
        finsum_eq_sum_of_support_subset _ (fun k _ => Finset.mem_univ k),
        finsum_eq_sum_of_support_subset _ (fun k _ => Finset.mem_univ k)]
      rw [← Fintype.sum_equiv (Equiv.Finset.union s t hd)
        (fun k : s ⊕ t => f (Equiv.Finset.union s t hd k)) f
        (fun k => rfl)]
      rw [Fintype.sum_sum_type]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro k _ <;> simp
    have detp_union : ∀ {s t : Finset ℕ} {A B' : Conjectures.Bsd.SeedC03.HMat ℕ},
        A.On s → B'.On t → Disjoint s t →
        ((A + B').restr (s ∪ t)).detP =
          (A.restr s).detP * (B'.restr t).detP := by
      intro s t A B' ha hb hd
      have hpd_iff : ((A + B').restr (s ∪ t)).PosDef ↔
          (A.restr s).PosDef ∧ (B'.restr t).PosDef := by
        rw [restr_posdef_iff, restr_posdef_iff, restr_posdef_iff]
        exact posdef_union_iff ha hb hd
      have hgdet : ((A + B').restr (s ∪ t)).mat.gdet =
          (A.restr s).mat.gdet * (B'.restr t).mat.gdet := by
        classical
        let e : Conjectures.Bsd.SeedC03.QCol ↥(s ∪ t) ≃ₗ[ℝ]
            Conjectures.Bsd.SeedC03.QCol s × Conjectures.Bsd.SeedC03.QCol t :=
          { toFun := fun x =>
              (⟨fun i _ => x ⟨i.val, Finset.mem_union_left t i.property⟩ (),
                ⟨Finset.univ, Finset.univ, by simp⟩⟩,
               ⟨fun i _ => x ⟨i.val, Finset.mem_union_right s i.property⟩ (),
                ⟨Finset.univ, Finset.univ, by simp⟩⟩)
            invFun := fun p =>
              ⟨fun i _ => if h : i.val ∈ s then p.1 ⟨i.val, h⟩ ()
                else p.2 ⟨i.val,
                  (Finset.mem_union.mp i.property).resolve_left h⟩ (),
               ⟨Finset.univ, Finset.univ, by simp⟩⟩
            map_add' := by
              intro x y
              apply Prod.ext <;> apply Conjectures.Bsd.SeedC03.QMat.ext <;> intro i j <;>
                simp [Conjectures.Bsd.SeedC03.QMat.add_apply]
            map_smul' := by
              intro r x
              apply Prod.ext <;> apply Conjectures.Bsd.SeedC03.QMat.ext <;> intro i j <;>
                simp [Conjectures.Bsd.SeedC03.QMat.smul_apply]
            left_inv := by
              intro x
              apply Conjectures.Bsd.SeedC03.QMat.ext
              intro i j
              cases j
              by_cases hi : i.val ∈ s
              · simp [hi]
              · have hit : i.val ∈ t :=
                  (Finset.mem_union.mp i.property).resolve_left hi
                simp [hi]
            right_inv := by
              rintro ⟨y, z⟩
              apply Prod.ext <;> apply Conjectures.Bsd.SeedC03.QMat.ext <;> intro i j <;>
                cases j
              · simp [i.property]
              · have hi : i.val ∉ s :=
                  fun h => (Finset.disjoint_left.mp hd h) i.property
                simp [hi] }
        have he_fst : ∀ (x : Conjectures.Bsd.SeedC03.QCol ↥(s ∪ t)) (i : s),
            (e x).1 i () = x ⟨i.val, Finset.mem_union_left t i.property⟩ () :=
          fun x i => rfl
        have he_snd : ∀ (x : Conjectures.Bsd.SeedC03.QCol ↥(s ∪ t)) (i : t),
            (e x).2 i () = x ⟨i.val, Finset.mem_union_right s i.property⟩ () :=
          fun x i => rfl
        have he_symm : ∀ (p : Conjectures.Bsd.SeedC03.QCol s × Conjectures.Bsd.SeedC03.QCol t)
            (k : ↥(s ∪ t)),
            (e.symm p) k () = if h : k.val ∈ s then p.1 ⟨k.val, h⟩ ()
              else p.2 ⟨k.val,
                (Finset.mem_union.mp k.property).resolve_left h⟩ () :=
          fun p k => rfl
        have hcol : ∀ (X : Conjectures.Bsd.SeedC03.QMat ↥(s ∪ t) ↥(s ∪ t))
            (x : Conjectures.Bsd.SeedC03.QCol ↥(s ∪ t)), X.colMap x = X * x :=
          fun X x => rfl
        have transport : e ∘ₗ ((A + B').restr (s ∪ t)).mat.colMap ∘ₗ e.symm =
            LinearMap.prodMap (A.restr s).mat.colMap
              (B'.restr t).mat.colMap := by
          apply LinearMap.ext
          rintro ⟨y, z⟩
          apply Prod.ext
          · apply Conjectures.Bsd.SeedC03.QMat.ext
            intro i j
            cases j
            show (e (((A + B').restr (s ∪ t)).mat.colMap
              (e.symm (y, z)))).1 i () = ((A.restr s).mat * y) i ()
            rw [he_fst, hcol, Conjectures.Bsd.SeedC03.QMat.mul_apply, finsum_union hd,
              Conjectures.Bsd.SeedC03.QMat.mul_apply]
            have ht0 : (∑ᶠ k : t,
                ((A + B').restr (s ∪ t)).mat
                  ⟨i.val, Finset.mem_union_left t i.property⟩
                  ⟨k.val, Finset.mem_union_right s k.property⟩ *
                (e.symm (y, z))
                  ⟨k.val, Finset.mem_union_right s k.property⟩ ()) = 0 := by
              apply finsum_eq_zero_of_forall_eq_zero
              intro k
              have hk : k.val ∉ s :=
                fun h => (Finset.disjoint_left.mp hd h) k.property
              have hi : i.val ∉ t :=
                fun h => (Finset.disjoint_left.mp hd i.property) h
              have e1 : ((A + B').restr (s ∪ t)).mat
                  ⟨i.val, Finset.mem_union_left t i.property⟩
                  ⟨k.val, Finset.mem_union_right s k.property⟩ = 0 := by
                show (A + B').restr (s ∪ t) _ _ = 0
                rw [restr_apply, add_apply]
                have hA : A i.val k.val = 0 := by
                  by_contra hne
                  exact hk (ha.2 hne)
                have hB : B' i.val k.val = 0 := by
                  by_contra hne
                  exact hi (hb.1 hne)
                rw [hA, hB, add_zero]
              rw [e1, zero_mul]
            rw [ht0, add_zero]
            apply finsum_congr
            intro k
            have hi : i.val ∉ t :=
              fun h => (Finset.disjoint_left.mp hd i.property) h
            have e1 : ((A + B').restr (s ∪ t)).mat
                ⟨i.val, Finset.mem_union_left t i.property⟩
                ⟨k.val, Finset.mem_union_left t k.property⟩ =
                A i.val k.val := by
              show (A + B').restr (s ∪ t) _ _ = A i.val k.val
              rw [restr_apply, add_apply]
              have hB : B' i.val k.val = 0 := by
                by_contra hne
                exact hi (hb.1 hne)
              rw [hB, add_zero]
            rw [e1, he_symm]
            simp only [k.property, dite_true]
            show A i.val k.val * y k () = (A.restr s).mat i k * y k ()
            rw [show (A.restr s).mat i k = A i.val k.val from restr_apply A s i k]
          · apply Conjectures.Bsd.SeedC03.QMat.ext
            intro i j
            cases j
            show (e (((A + B').restr (s ∪ t)).mat.colMap
              (e.symm (y, z)))).2 i () = ((B'.restr t).mat * z) i ()
            rw [he_snd, hcol, Conjectures.Bsd.SeedC03.QMat.mul_apply, finsum_union hd,
              Conjectures.Bsd.SeedC03.QMat.mul_apply]
            have hs0 : (∑ᶠ k : s,
                ((A + B').restr (s ∪ t)).mat
                  ⟨i.val, Finset.mem_union_right s i.property⟩
                  ⟨k.val, Finset.mem_union_left t k.property⟩ *
                (e.symm (y, z))
                  ⟨k.val, Finset.mem_union_left t k.property⟩ ()) = 0 := by
              apply finsum_eq_zero_of_forall_eq_zero
              intro k
              have hk : k.val ∉ t :=
                fun h => (Finset.disjoint_left.mp hd k.property) h
              have hi : i.val ∉ s :=
                fun h => (Finset.disjoint_left.mp hd h) i.property
              have e1 : ((A + B').restr (s ∪ t)).mat
                  ⟨i.val, Finset.mem_union_right s i.property⟩
                  ⟨k.val, Finset.mem_union_left t k.property⟩ = 0 := by
                show (A + B').restr (s ∪ t) _ _ = 0
                rw [restr_apply, add_apply]
                have hA : A i.val k.val = 0 := by
                  by_contra hne
                  exact hi (ha.1 hne)
                have hB : B' i.val k.val = 0 := by
                  by_contra hne
                  exact hk (hb.2 hne)
                rw [hA, hB, add_zero]
              rw [e1, zero_mul]
            rw [hs0, zero_add]
            apply finsum_congr
            intro k
            have hi : i.val ∉ s :=
              fun h => (Finset.disjoint_left.mp hd h) i.property
            have e1 : ((A + B').restr (s ∪ t)).mat
                ⟨i.val, Finset.mem_union_right s i.property⟩
                ⟨k.val, Finset.mem_union_right s k.property⟩ =
                B' i.val k.val := by
              show (A + B').restr (s ∪ t) _ _ = B' i.val k.val
              rw [restr_apply, add_apply]
              have hA : A i.val k.val = 0 := by
                by_contra hne
                exact hi (ha.1 hne)
              rw [hA, zero_add]
            rw [e1, he_symm]
            have hk : k.val ∉ s :=
              fun h => (Finset.disjoint_left.mp hd h) k.property
            simp only [hk, dite_false]
            show B' i.val k.val * z k () = (B'.restr t).mat i k * z k ()
            rw [show (B'.restr t).mat i k = B' i.val k.val from
              restr_apply B' t i k]
        have hdet : LinearMap.det ((A + B').restr (s ∪ t)).mat.colMap =
            LinearMap.det (A.restr s).mat.colMap *
              LinearMap.det (B'.restr t).mat.colMap := by
          have hM : ((A + B').restr (s ∪ t)).mat.colMap =
              e.symm ∘ₗ (LinearMap.prodMap (A.restr s).mat.colMap
                (B'.restr t).mat.colMap) ∘ₗ e := by
            apply LinearMap.ext
            intro x
            apply e.injective
            show e (((A + B').restr (s ∪ t)).mat.colMap x) =
              e (e.symm ((LinearMap.prodMap (A.restr s).mat.colMap
                (B'.restr t).mat.colMap) (e x)))
            rw [LinearEquiv.apply_symm_apply]
            have := LinearMap.congr_fun transport (e x)
            simpa using this
          rw [hM]
          have hconj := LinearMap.det_conj
            (LinearMap.prodMap (A.restr s).mat.colMap
              (B'.restr t).mat.colMap) e.symm
          simp only [LinearEquiv.symm_symm] at hconj
          rw [hconj, LinearMap.det_prodMap]
        simp only [Conjectures.Bsd.SeedC03.QMat.gdet, hdet, abs_mul,
          Real.sqrt_mul (abs_nonneg _), Real.sqrt_mul (Real.sqrt_nonneg _)]
      by_cases hA : (A.restr s).PosDef <;> by_cases hB : (B'.restr t).PosDef
      · have hAB : ((A + B').restr (s ∪ t)).PosDef := hpd_iff.mpr ⟨hA, hB⟩
        simp only [Conjectures.Bsd.SeedC03.HMat.detP, hAB, hA, hB, if_true,
          Conjectures.Bsd.SeedC03.HMat.det, hgdet]
      · have hAB : ¬ ((A + B').restr (s ∪ t)).PosDef :=
          fun h => hB (hpd_iff.mp h).2
        simp only [Conjectures.Bsd.SeedC03.HMat.detP, hAB, hB, if_false, mul_zero]
      · have hAB : ¬ ((A + B').restr (s ∪ t)).PosDef :=
          fun h => hA (hpd_iff.mp h).1
        simp only [Conjectures.Bsd.SeedC03.HMat.detP, hAB, hA, if_false, zero_mul]
      · have hAB : ¬ ((A + B').restr (s ∪ t)).PosDef :=
          fun h => hA (hpd_iff.mp h).1
        simp only [Conjectures.Bsd.SeedC03.HMat.detP, hAB, hA, if_false, zero_mul]
    have diagid_detp : ∀ (s : Finset ℕ), ((Conjectures.Bsd.SeedC03.HMat.diagId s).restr s).detP = 1 := by
      intro s
      have hrestr : (Conjectures.Bsd.SeedC03.HMat.diagId s).restr s = 1 := by
        apply Conjectures.Bsd.SeedC03.HMat.ext_apply
        intro i j
        have e1 : ((Conjectures.Bsd.SeedC03.HMat.diagId s).restr s) i j = if i = j then 1 else 0 := by
          show ((Conjectures.Bsd.SeedC03.QMat.select (Subtype.val : s → ℕ) * (Conjectures.Bsd.SeedC03.HMat.diagId s).mat *
            (Conjectures.Bsd.SeedC03.QMat.select (Subtype.val : s → ℕ)).adj :
            Conjectures.Bsd.SeedC03.QMat s s).toMatrix i j) = _
          rw [Conjectures.Bsd.SeedC03.QMat.mul_apply,
            finsum_eq_single _ j.val (fun k hk => by
              simp [Conjectures.Bsd.SeedC03.QMat.adj_apply, Conjectures.Bsd.SeedC03.QMat.select_apply,
                show ¬(j.val = k) from fun h => hk h.symm])]
          simp only [Conjectures.Bsd.SeedC03.QMat.adj_apply, Conjectures.Bsd.SeedC03.QMat.select_apply,
            if_true, star_one, mul_one]
          rw [Conjectures.Bsd.SeedC03.QMat.mul_apply,
            finsum_eq_single _ i.val (fun k hk => by
              simp [Conjectures.Bsd.SeedC03.QMat.select_apply,
                show ¬(i.val = k) from fun h => hk h.symm])]
          rw [Conjectures.Bsd.SeedC03.QMat.select_apply, Conjectures.Bsd.SeedC03.HMat.mat_diagId,
            Conjectures.Bsd.SeedC03.QMat.diagId_apply]
          simp only [if_true, one_mul, i.property, true_and, Subtype.ext_iff]
        have e2 : (1 : Conjectures.Bsd.SeedC03.HMat s) i j = if i = j then 1 else 0 := by
          show ((1 : Conjectures.Bsd.SeedC03.HMat s).mat.toMatrix i j) = _
          rw [Conjectures.Bsd.SeedC03.HMat.mat_one, Conjectures.Bsd.SeedC03.QMat.one_apply]
        rw [e1, e2]
      rw [hrestr]
      have hpos : (1 : Conjectures.Bsd.SeedC03.HMat s).PosDef := by
        intro x hx0
        have quad_eq : (1 : Conjectures.Bsd.SeedC03.HMat s).quad x =
            ∑ i : s, (star (x.toMatrix i ()) * x.toMatrix i ()).re := by
          have entry : ∀ i j : s, (1 : Conjectures.Bsd.SeedC03.HMat s) i j =
              if i = j then 1 else 0 := by
            intro i j
            show ((1 : Conjectures.Bsd.SeedC03.HMat s).mat.toMatrix i j) = _
            rw [Conjectures.Bsd.SeedC03.HMat.mat_one, Conjectures.Bsd.SeedC03.QMat.one_apply]
          have hmul : ∀ k : s,
              (Conjectures.Bsd.SeedC03.QMat.adj x * (1 : Conjectures.Bsd.SeedC03.HMat s).mat).toMatrix () k =
              star (x.toMatrix k ()) := by
            intro k
            rw [Conjectures.Bsd.SeedC03.QMat.mul_apply]
            simp only [Conjectures.Bsd.SeedC03.QMat.adj_apply, entry]
            rw [finsum_eq_single _ k (fun k1 hk1 => by
              simp [show ¬(k1 = k) from hk1])]
            simp
          simp only [Conjectures.Bsd.SeedC03.HMat.quad, Conjectures.Bsd.SeedC03.QMat.tr]
          rw [finsum_eq_single _ () (fun i hi => absurd (Subsingleton.elim i ()) hi),
            Conjectures.Bsd.SeedC03.QMat.mul_apply]
          simp only [hmul]
          rw [finsum_eq_sum_of_support_subset _ (fun k _ => Finset.mem_univ k)]
          have re_sum : ∀ (w : Finset s) (f : s → Quaternion ℝ),
              (∑ i ∈ w, f i).re = ∑ i ∈ w, (f i).re := by
            intro w f
            induction w using Finset.induction with
            | empty => simp
            | insert a w hat ih =>
              rw [Finset.sum_insert hat, Finset.sum_insert hat, ← ih]; simp
          exact re_sum _ _
        rw [quad_eq]
        apply Finset.sum_pos'
        · intro i _
          rw [Quaternion.star_mul_self]
          simp [Quaternion.normSq_nonneg]
        · obtain ⟨i, hi⟩ : ∃ i, x.toMatrix i () ≠ 0 := by
            by_contra h
            push_neg at h
            apply hx0
            apply Conjectures.Bsd.SeedC03.QMat.ext
            intro i j
            cases j
            simp [h i]
          refine ⟨i, Finset.mem_univ i, ?_⟩
          rw [Quaternion.star_mul_self]
          simp
          exact lt_of_le_of_ne Quaternion.normSq_nonneg (by
            intro h
            apply hi
            exact Quaternion.normSq_eq_zero.mp h.symm)
      have hgdet : (1 : Conjectures.Bsd.SeedC03.QMat s s).gdet = 1 := by
        have hc : (1 : Conjectures.Bsd.SeedC03.QMat s s).colMap = 1 :=
          LinearMap.ext fun x => by show (1 : Conjectures.Bsd.SeedC03.QMat s s) * x = x; exact Conjectures.Bsd.SeedC03.QMat.one_mul x
        simp [Conjectures.Bsd.SeedC03.QMat.gdet, hc]
      simp [Conjectures.Bsd.SeedC03.HMat.detP, hpos, Conjectures.Bsd.SeedC03.HMat.det, hgdet]
    have diagid_on : ∀ (u : Finset ℕ), (Conjectures.Bsd.SeedC03.HMat.diagId u).On u := by
      intro u
      constructor
      · intro i j hij
        by_contra hi
        apply hij
        rw [Conjectures.Bsd.SeedC03.HMat.mat_diagId, Conjectures.Bsd.SeedC03.QMat.diagId_apply]
        simp [hi]
      · intro i j hij
        by_contra hj
        apply hij
        rw [Conjectures.Bsd.SeedC03.HMat.mat_diagId, Conjectures.Bsd.SeedC03.QMat.diagId_apply]
        simp [show ¬(i ∈ u ∧ i = j) from fun h => hj (h.2 ▸ h.1)]
    have h := detp_union ha (diagid_on (t \ s)) Finset.disjoint_sdiff
    rw [Finset.union_sdiff_of_subset hst, diagid_detp, mul_one] at h
    rw [add_comm]
    exact h
  have diagid_detp_restr : (∀ {s : Finset ℕ}, ((Conjectures.Bsd.SeedC03.HMat.diagId s).restr s).detP = 1) := by
    intro s
    have hrestr : (Conjectures.Bsd.SeedC03.HMat.diagId s).restr s = 1 := by
      apply Conjectures.Bsd.SeedC03.HMat.ext_apply
      intro i j
      have e1 : ((Conjectures.Bsd.SeedC03.HMat.diagId s).restr s) i j = if i = j then 1 else 0 := by
        show ((Conjectures.Bsd.SeedC03.QMat.select (Subtype.val : s → ℕ) * (Conjectures.Bsd.SeedC03.HMat.diagId s).mat *
          (Conjectures.Bsd.SeedC03.QMat.select (Subtype.val : s → ℕ)).adj :
          Conjectures.Bsd.SeedC03.QMat s s).toMatrix i j) = _
        rw [Conjectures.Bsd.SeedC03.QMat.mul_apply,
          finsum_eq_single _ j.val (fun k hk => by
            simp [Conjectures.Bsd.SeedC03.QMat.adj_apply, Conjectures.Bsd.SeedC03.QMat.select_apply,
              show ¬(j.val = k) from fun h => hk h.symm])]
        simp only [Conjectures.Bsd.SeedC03.QMat.adj_apply, Conjectures.Bsd.SeedC03.QMat.select_apply,
          if_true, star_one, mul_one]
        rw [Conjectures.Bsd.SeedC03.QMat.mul_apply,
          finsum_eq_single _ i.val (fun k hk => by
            simp [Conjectures.Bsd.SeedC03.QMat.select_apply,
              show ¬(i.val = k) from fun h => hk h.symm])]
        rw [Conjectures.Bsd.SeedC03.QMat.select_apply, Conjectures.Bsd.SeedC03.HMat.mat_diagId,
          Conjectures.Bsd.SeedC03.QMat.diagId_apply]
        simp only [if_true, one_mul, i.property, true_and, Subtype.ext_iff]
      have e2 : (1 : Conjectures.Bsd.SeedC03.HMat s) i j = if i = j then 1 else 0 := by
        show ((1 : Conjectures.Bsd.SeedC03.HMat s).mat.toMatrix i j) = _
        rw [Conjectures.Bsd.SeedC03.HMat.mat_one, Conjectures.Bsd.SeedC03.QMat.one_apply]
      rw [e1, e2]
    rw [hrestr]
    have hpos : (1 : Conjectures.Bsd.SeedC03.HMat s).PosDef := by
      intro x hx0
      have quad_eq : (1 : Conjectures.Bsd.SeedC03.HMat s).quad x =
          ∑ i : s, (star (x.toMatrix i ()) * x.toMatrix i ()).re := by
        have entry : ∀ i j : s, (1 : Conjectures.Bsd.SeedC03.HMat s) i j =
            if i = j then 1 else 0 := by
          intro i j
          show ((1 : Conjectures.Bsd.SeedC03.HMat s).mat.toMatrix i j) = _
          rw [Conjectures.Bsd.SeedC03.HMat.mat_one, Conjectures.Bsd.SeedC03.QMat.one_apply]
        have hmul : ∀ k : s,
            (Conjectures.Bsd.SeedC03.QMat.adj x * (1 : Conjectures.Bsd.SeedC03.HMat s).mat).toMatrix () k =
            star (x.toMatrix k ()) := by
          intro k
          rw [Conjectures.Bsd.SeedC03.QMat.mul_apply]
          simp only [Conjectures.Bsd.SeedC03.QMat.adj_apply, entry]
          rw [finsum_eq_single _ k (fun k1 hk1 => by
            simp [show ¬(k1 = k) from hk1])]
          simp
        simp only [Conjectures.Bsd.SeedC03.HMat.quad, Conjectures.Bsd.SeedC03.QMat.tr]
        rw [finsum_eq_single _ () (fun i hi => absurd (Subsingleton.elim i ()) hi),
          Conjectures.Bsd.SeedC03.QMat.mul_apply]
        simp only [hmul]
        rw [finsum_eq_sum_of_support_subset _ (fun k _ => Finset.mem_univ k)]
        have re_sum : ∀ (w : Finset s) (f : s → Quaternion ℝ),
            (∑ i ∈ w, f i).re = ∑ i ∈ w, (f i).re := by
          intro w f
          induction w using Finset.induction with
          | empty => simp
          | insert a w hat ih =>
            rw [Finset.sum_insert hat, Finset.sum_insert hat, ← ih]; simp
        exact re_sum _ _
      rw [quad_eq]
      apply Finset.sum_pos'
      · intro i _
        rw [Quaternion.star_mul_self]
        simp [Quaternion.normSq_nonneg]
      · obtain ⟨i, hi⟩ : ∃ i, x.toMatrix i () ≠ 0 := by
          by_contra h
          push_neg at h
          apply hx0
          apply Conjectures.Bsd.SeedC03.QMat.ext
          intro i j
          cases j
          simp [h i]
        refine ⟨i, Finset.mem_univ i, ?_⟩
        rw [Quaternion.star_mul_self]
        simp
        exact lt_of_le_of_ne Quaternion.normSq_nonneg (by
          intro h
          apply hi
          exact Quaternion.normSq_eq_zero.mp h.symm)
    have hgdet : (1 : Conjectures.Bsd.SeedC03.QMat s s).gdet = 1 := by
      have hc : (1 : Conjectures.Bsd.SeedC03.QMat s s).colMap = 1 :=
        LinearMap.ext fun x => by show (1 : Conjectures.Bsd.SeedC03.QMat s s) * x = x; exact Conjectures.Bsd.SeedC03.QMat.one_mul x
      simp [Conjectures.Bsd.SeedC03.QMat.gdet, hc]
    simp [Conjectures.Bsd.SeedC03.HMat.detP, hpos, Conjectures.Bsd.SeedC03.HMat.det, hgdet]
  have valid_on : (∀ {s : Finset ℕ} {A : Conjectures.Bsd.SeedC03.HMat ℕ}, (Conjectures.Bsd.SeedC04.WallDom.rat s).Valid A → A.On s) := by
    intro s A hA
    have valid_on : ∀ {s : Finset ℕ} {A : Conjectures.Bsd.SeedC03.HMat ℕ},
        (Conjectures.Bsd.SeedC04.WallDom.rat s).Valid A → A.On s := by
      intro s A hA
      exact ⟨fun {i j} hij => hA.1.1 hij, fun {i j} hij => hA.1.2 hij⟩
    exact valid_on hA
  rw [detp_diagid hst (valid_on hA), diagid_detp_restr, one_mul]
