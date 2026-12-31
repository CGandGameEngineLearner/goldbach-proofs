import Mathlib

theorem Conjectures.SampleCompression.StableTaggedTraces : (by
  classical
  let vc (X : Type) (H : Set (X → Bool)) (d : ℕ) : Prop :=
    ∀ T : Finset X, (∀ f : X → Bool, ∃ h ∈ H, ∀ x ∈ T, h x = f x) → T.card ≤ d
  exact ∀ (X : Type) [Fintype X] (H : Set (X → Bool)) (I : Type) [Fintype I] [Nonempty I] (D : I → Finset (X × Bool) → X → Bool) (d : ℕ),
    0 < d → vc X H d → (∃ i, D i ∅ ∈ H) →
    let pool (C : Finset (X × Bool)) := Finset.univ.filter fun h : X → Bool =>
      ∃ i T, T ⊆ C ∧ D i T = h ∧ h ∈ H ∧ ∀ p ∈ T, h p.1 = p.2
    let trace (C : Finset (X × Bool)) (h : X → Bool) := C.filter fun p => h p.1 = p.2
    let patterns (C : Finset (X × Bool)) := (pool C).image (trace C)
    let stable (S C : Finset (X × Bool)) := ∀ p ∈ S,
      32 * (patterns (insert p C)).card ≤ 33 * (patterns C).card
    ∀ S : Finset (X × Bool), (∃ h ∈ H, ∀ p ∈ S, h p.1 = p.2) →
    ∃ C ⊆ S, C.card < 256*d ∧ stable S C) := by
  classical
  intro vc X _ H I _ _ D d hd hv h0 pool trace patterns stable S hS
  obtain ⟨f,hf,fit⟩ := hS
  by_contra! bad
  have grow (n : ℕ) (hn : n ≤ 256*d) :
      ∃ C ⊆ S, C.card = n ∧ 33^n ≤ 32^n * (patterns C).card := by
    induction n with
    | zero =>
      obtain ⟨i,hi⟩ := h0
      have hp : D i ∅ ∈ pool ∅ := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,i,∅,Finset.Subset.refl _,rfl,hi,by simp⟩
      have hh : (patterns ∅).Nonempty := ⟨_,Finset.mem_image_of_mem _ hp⟩
      exact ⟨∅,Finset.empty_subset _,rfl,by simpa using Finset.card_pos.mpr hh⟩
    | succ n ih =>
      obtain ⟨C,hC,en,g⟩ := ih (by omega)
      have nh : ¬stable S C := bad C hC (by omega)
      unfold stable at nh
      push Not at nh
      obtain ⟨p,hs,hp⟩ := nh
      have pc : p ∉ C := by intro h; rw [Finset.insert_eq_of_mem h] at hp; omega
      refine ⟨insert p C,Finset.insert_subset hs hC,by rw [Finset.card_insert_of_notMem pc,en],?_⟩
      rw [pow_succ,pow_succ]
      nlinarith [Nat.mul_le_mul_left (32^n) hp.le]
  obtain ⟨C,hC,en,hg⟩ := grow (256*d) le_rfl
  let A := (patterns C).shatterer
  have size (t) (ht : t ∈ A) : t ⊆ C ∧ t.card ≤ d := by
    have sh := Finset.mem_shatterer.mp ht
    obtain ⟨v,hv',tv⟩ := sh.exists_superset
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv'
    have tc : t ⊆ C := tv.trans (Finset.filter_subset _ _)
    refine ⟨tc,?_⟩
    have inj : Set.InjOn Prod.fst (↑t : Set (X × Bool)) := by
      intro p hp q hq e
      exact Prod.ext e ((fit p (hC (tc hp))).symm.trans ((congrArg f e).trans (fit q (hC (tc hq)))))
    rw [← Finset.card_image_of_injOn inj]
    apply hv
    intro g
    obtain ⟨b,hb,eb⟩ := sh (Finset.filter_subset (fun p => g p.1 = p.2) t)
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨_,_,_,_,_,qh,_⟩ := Finset.mem_filter.mp hq
    refine ⟨q,qh,?_⟩
    intro x hx
    obtain ⟨⟨x,y⟩,hy,rfl⟩ := Finset.mem_image.mp hx
    have e : (x,y) ∈ t ∩ trace C q ↔ (x,y) ∈ t.filter (fun p => g p.1 = p.2) := by rw [eb]
    simp only [trace,Finset.mem_inter,Finset.mem_filter,hy,tc hy,true_and] at e
    change q x = g x
    cases hq : q x <;> cases hg : g x <;> cases y <;> simp [hq,hg] at e ⊢
  have bound : (patterns C).card * 256^(255*d) ≤ 257^(256*d) := by
    have sub : A ⊆ C.powerset := fun t ht => Finset.mem_powerset.mpr (size t ht).1
    calc
      _ ≤ A.card * 256^(255*d) := Nat.mul_le_mul_right _ (Finset.card_le_card_shatterer _)
      _ = ∑ _t ∈ A, 256^(255*d) := by simp
      _ ≤ ∑ t ∈ A, 256^(C \ t).card := by
        apply Finset.sum_le_sum
        intro t ht
        obtain ⟨tc,ts⟩ := size t ht
        rw [Finset.card_sdiff_of_subset tc]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ ∑ t ∈ C.powerset, 256^(C \ t).card :=
        Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
      _ = _ := by
        simpa [en] using (Finset.prod_add (fun _ => (1:ℕ)) (fun _ => 256) C).symm
  have hc : 33^(256*d) * 256^(255*d) ≤ 32^(256*d) * 257^(256*d) := by
    apply le_trans (Nat.mul_le_mul_right _ hg)
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ bound
  rw [pow_mul,pow_mul,pow_mul,pow_mul,← mul_pow,← mul_pow] at hc
  exact (Nat.pow_lt_pow_left (by decide : 32^256 * 257^256 < 33^256 * 256^255) hd.ne').not_ge hc
