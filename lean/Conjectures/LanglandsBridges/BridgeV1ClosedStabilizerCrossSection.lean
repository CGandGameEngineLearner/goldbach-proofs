import Mathlib

theorem cs_seq {N : Type} [Group N] (H : Subgroup N) (K : ℕ → Subgroup N)
    (hK : ∀ i, K (i+1) ≤ K i) :
    ∃ a : ℕ → N → N, (∀ i x, ∃ h ∈ H, ∃ k ∈ K i, a i x = h * x * k) ∧
      (∀ i x, (a i x)⁻¹ * a (i+1) x ∈ K i) ∧
      (∀ i x y, (∃ h ∈ H, ∃ k ∈ K i, y = h * x * k) → a i y = a i x) := by
  classical
  let C : ℕ → N → Set N := fun i x => {z | ∃ h ∈ H, ∃ k ∈ K i, z = h * x * k}
  have hC : ∀ i x y, y ∈ C i x → C i y = C i x := by
    rintro i x y ⟨h, hh, k, hk, rfl⟩
    ext z
    constructor
    · rintro ⟨h', hh', k', hk', rfl⟩
      exact ⟨h' * h, H.mul_mem hh' hh, k * k', (K i).mul_mem hk hk', by group⟩
    · rintro ⟨h', hh', k', hk', rfl⟩
      exact ⟨h' * h⁻¹, H.mul_mem hh' (H.inv_mem hh), k⁻¹ * k',
        (K i).mul_mem ((K i).inv_mem hk) hk', by group⟩
  let rep : Set N → N := fun S => if h : S.Nonempty then h.some else 1
  have hrep : ∀ S : Set N, S.Nonempty → rep S ∈ S := by
    intro S h
    have : rep S = h.some := by simp only [rep, h, dite_true]
    rw [this]; exact h.some_mem
  let a : ℕ → N → N := fun i => Nat.rec (fun x => rep (C 0 x))
    (fun i f x => rep {z | z ∈ C (i+1) x ∧ (f x)⁻¹ * z ∈ K i}) i
  have ha0 : ∀ x, a 0 x = rep (C 0 x) := fun x => rfl
  have ha1 : ∀ i x, a (i+1) x = rep {z | z ∈ C (i+1) x ∧ (a i x)⁻¹ * z ∈ K i} := fun i x => rfl
  have hne : ∀ i x, a i x ∈ C i x → a (i+1) x ∈ {z | z ∈ C (i+1) x ∧ (a i x)⁻¹ * z ∈ K i} := by
    rintro i x ⟨h, hh, k, hk, e⟩
    rw [ha1]
    apply hrep
    refine ⟨h * x, ⟨h, hh, 1, (K _).one_mem, by group⟩, ?_⟩
    rw [e]
    have : (h * x * k)⁻¹ * (h * x) = k⁻¹ := by group
    rw [this]; exact (K i).inv_mem hk
  have hmem : ∀ i x, a i x ∈ C i x := by
    intro i
    induction i with
    | zero =>
      intro x
      rw [ha0]
      exact hrep _ ⟨x, 1, H.one_mem, 1, (K _).one_mem, by group⟩
    | succ i ih => intro x; exact (hne i x (ih x)).1
  refine ⟨a, hmem, fun i x => (hne i x (hmem i x)).2, ?_⟩
  intro i
  induction i with
  | zero => intro x y h; rw [ha0, ha0, hC 0 x y h]
  | succ i ih =>
    intro x y h
    have h2 : a i y = a i x := by
      obtain ⟨h, hh, k, hk, e⟩ := h
      exact ih x y ⟨h, hh, k, hK i hk, e⟩
    rw [ha1, ha1, h2, hC (i+1) x y h]

theorem cs_sec {N : Type} [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [T2Space N]
    (H : Subgroup N) (K : ℕ → Subgroup N) (hH : IsClosed (H : Set N))
    (hc : ∀ i, IsCompact (K i : Set N)) (hK : ∀ i, K (i+1) ≤ K i)
    (hb : ∀ V : Set N, IsOpen V → 1 ∈ V → ∃ i, (K i : Set N) ⊆ V) :
    ∃ s : N → N, (∀ x, s x * x⁻¹ ∈ H) ∧ (∀ h ∈ H, ∀ x, s (h * x) = s x) ∧
      (∀ i x y, x⁻¹ * y ∈ K i → (s x)⁻¹ * s y ∈ K i) := by
  obtain ⟨a, ha, hs, hi⟩ := cs_seq H K hK
  have hone : ∀ g : N, (∀ i, g ∈ K i) → g = 1 := by
    intro g hg
    by_contra hne
    obtain ⟨i, h⟩ := hb {g}ᶜ isOpen_compl_singleton (fun h => hne (Set.mem_singleton_iff.1 h).symm)
    exact h (hg i) rfl
  have hex : ∀ x, ∃ z, ∀ i, (a i x)⁻¹ * z ∈ K i := by
    intro x
    have h := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun i => (fun z => (a i x)⁻¹ * z) ⁻¹' (K i : Set N))
      (by
        intro i z hz
        have h1 : (a (i+1) x)⁻¹ * z ∈ K (i+1) := hz
        have h2 := (K i).mul_mem (hs i x) (hK i h1)
        have e : (a i x)⁻¹ * a (i+1) x * ((a (i+1) x)⁻¹ * z) = (a i x)⁻¹ * z := by group
        rw [e] at h2
        exact h2)
      (fun i => ⟨a i x, by simp [(K i).one_mem]⟩)
      ((Homeomorph.mulLeft (a 0 x)⁻¹).isCompact_preimage.2 (hc 0))
      (fun i => (hc i).isClosed.preimage (continuous_const_mul _))
    obtain ⟨z, hz⟩ := h
    exact ⟨z, fun i => Set.mem_iInter.1 hz i⟩
  choose s hsx using hex
  refine ⟨s, ?_, ?_, ?_⟩
  · intro x
    by_contra hn
    obtain ⟨i, h⟩ := hb ((fun n => s x * n * x⁻¹) ⁻¹' (H : Set N)ᶜ)
      (hH.isOpen_compl.preimage (by fun_prop)) (by simpa using hn)
    obtain ⟨h', hh', k, hk, e⟩ := ha i x
    have h1 := (K i).mul_mem ((K i).inv_mem (hsx x i)) ((K i).inv_mem hk)
    apply h h1
    have e2 : s x * (((a i x)⁻¹ * s x)⁻¹ * k⁻¹) * x⁻¹ = h' := by rw [e]; group
    change s x * (((a i x)⁻¹ * s x)⁻¹ * k⁻¹) * x⁻¹ ∈ H
    rw [e2]; exact hh'
  · intro h hh x
    have h1 : (s x)⁻¹ * s (h * x) = 1 := by
      apply hone
      intro i
      have h2 := hsx (h * x) i
      rw [hi i x (h * x) ⟨h, hh, 1, (K i).one_mem, by group⟩] at h2
      have h3 := (K i).mul_mem ((K i).inv_mem (hsx x i)) h2
      have e : ((a i x)⁻¹ * s x)⁻¹ * ((a i x)⁻¹ * s (h * x)) = (s x)⁻¹ * s (h * x) := by group
      rw [e] at h3; exact h3
    exact (inv_mul_eq_one.1 h1).symm
  · intro i x y hxy
    have h2 := hsx y i
    rw [hi i x y ⟨1, H.one_mem, x⁻¹ * y, hxy, by group⟩] at h2
    have h3 := (K i).mul_mem ((K i).inv_mem (hsx x i)) h2
    have e : ((a i x)⁻¹ * s x)⁻¹ * ((a i x)⁻¹ * s y) = (s x)⁻¹ * s y := by group
    rw [e] at h3; exact h3

theorem Conjectures.LanglandsBridges.BridgeV1ClosedStabilizerCrossSection : (by
  classical
  exact
    ∀ (N : Type) [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
      [T2Space N] [LocallyCompactSpace N] [SecondCountableTopology N]
      (H : Subgroup N) (K : ℕ → Subgroup N),
      IsClosed (H : Set N) →
      (∀ i, IsCompact (K i : Set N) ∧ IsOpen (K i : Set N)) →
      (∀ i, K (i+1) ≤ K i) →
      (∀ V : Set N, IsOpen V → 1 ∈ V → ∃ i, (K i : Set N) ⊆ V) →
      ∃ (s : N → N) (S : Set N) (E : (↥H) × S ≃ₜ N),
        Continuous s ∧ S = Set.range s ∧ IsClosed S ∧
        (∀ x, x * (s x)⁻¹ ∈ H) ∧
        (∀ x y, s x = s y ↔ x*y⁻¹ ∈ H) ∧
        (∀ i x y, x⁻¹*y ∈ K i → (s x)⁻¹ * s y ∈ K i) ∧
        (∀ h t, E (h,t) = h.val * t.val) ∧
        (∀ x, (E.symm x).2.val = s x)) := by
  classical
  intro N _ _ _ _ _ _ H K hH hKc hK hb
  obtain ⟨s, h1, h2, h3⟩ := cs_sec H K hH (fun i => (hKc i).1) hK hb
  have hcont : Continuous s := by
    rw [continuous_iff_continuousAt]
    intro x U hU
    obtain ⟨V, hVU, hV, hxV⟩ := mem_nhds_iff.1 hU
    obtain ⟨i, hi⟩ := hb ((fun n => s x * n) ⁻¹' V) (hV.preimage (continuous_const_mul _))
      (by simpa using hxV)
    have ho : IsOpen ((fun y => x⁻¹ * y) ⁻¹' (K i : Set N)) :=
      (hKc i).2.preimage (continuous_const_mul _)
    rw [Filter.mem_map]
    refine Filter.mem_of_superset (ho.mem_nhds (x := x) (by simp [(K i).one_mem])) ?_
    intro y hy
    change s y ∈ U
    have h := hi (h3 i x y hy)
    have h' : s x * ((s x)⁻¹ * s y) ∈ V := h
    rw [mul_inv_cancel_left] at h'
    exact hVU h'
  have hidem : ∀ x, s (s x) = s x := by
    intro x
    have h := h2 _ (h1 x) x
    rwa [inv_mul_cancel_right] at h
  have hS : Set.range s = {z | s z = z} := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩; exact hidem x
    · intro h; exact ⟨z, h⟩
  have h1' : ∀ x, x * (s x)⁻¹ ∈ H := by
    intro x
    have h := H.inv_mem (h1 x)
    rwa [mul_inv_rev, inv_inv] at h
  have hfix : ∀ t : Set.range s, s t.val = t.val := by
    rintro ⟨_, x, rfl⟩; exact hidem x
  let E : (↥H) × (Set.range s) ≃ₜ N :=
    { toFun := fun z => z.1.val * z.2.val
      invFun := fun x => (⟨x * (s x)⁻¹, h1' x⟩, ⟨s x, x, rfl⟩)
      left_inv := by
        rintro ⟨h, t⟩
        have e : s (h.val * t.val) = t.val := by rw [h2 _ h.2, hfix]
        apply Prod.ext
        · apply Subtype.ext
          change h.val * t.val * (s (h.val * t.val))⁻¹ = h.val
          rw [e]; group
        · apply Subtype.ext
          exact e
      right_inv := by
        intro x
        change x * (s x)⁻¹ * s x = x
        group
      continuous_toFun := by fun_prop
      continuous_invFun := by
        apply Continuous.prodMk
        · exact Continuous.subtype_mk (continuous_id.mul hcont.inv) _
        · exact Continuous.subtype_mk hcont _ }
  refine ⟨s, Set.range s, E, hcont, rfl, ?_, h1', ?_, h3, fun h t => rfl, fun x => rfl⟩
  · rw [hS]; exact isClosed_eq hcont continuous_id
  · intro x y
    constructor
    · intro h
      have h4 := H.mul_mem (h1' x) (h1 y)
      rw [h] at h4
      have e : x * (s y)⁻¹ * (s y * y⁻¹) = x * y⁻¹ := by group
      rwa [e] at h4
    · intro h
      have h4 := h2 _ h y
      rwa [inv_mul_cancel_right] at h4
