import Mathlib
open Finset
set_option maxHeartbeats 2700000 in

theorem Conjectures.SampleCompression.ForcedTraceErrors : (by
  classical
  exact ∀ (X : Type) [Fintype X] (H : Set (X → Bool)) (I : Type) [Fintype I] [Nonempty I] (D : I → Finset (X × Bool) → X → Bool),
    let pool (C : Finset (X × Bool)) := Finset.univ.filter fun h : X → Bool =>
      ∃ i T, T ⊆ C ∧ D i T = h ∧ h ∈ H ∧ ∀ p ∈ T, h p.1 = p.2
    let trace (C : Finset (X × Bool)) (h : X → Bool) := C.filter fun p => h p.1 = p.2
    let patterns (C : Finset (X × Bool)) := (pool C).image (trace C)
    let stable (S C : Finset (X × Bool)) := ∀ p ∈ S,
      32 * (patterns (insert p C)).card ≤ 33 * (patterns C).card
    let forced (C : Finset (X × Bool)) (p : X × Bool) (u : Finset (X × Bool)) :=
      ∀ h ∈ pool (insert p C), trace C h = u → h p.1 ≠ p.2
    ∀ S C : Finset (X × Bool), C ⊆ S → (pool C).Nonempty → stable S C →
    (¬ ∃ w : (X → Bool) → ℝ,
      (∀ h ∈ pool C, 0 ≤ w h) ∧ (∑ h ∈ pool C, w h) = 1 ∧
      ∀ p ∈ S, (∑ h ∈ pool C, if h p.1 = p.2 then 0 else w h) ≤ 1/8) →
    ∃ p ∈ S, 3 * (patterns C).card < 32 * ((patterns C).filter (forced C p)).card) := by
  classical
  intro X _ H I _ _ D pool tr pat stable forced S C sub ne hs hn
  by_contra! nope
  apply hn
  have hex (u) (hu : u ∈ pat C) : ∃ g ∈ pool C, tr C g = u := mem_image.mp hu
  choose! g hg eg using hex
  let R := (pat C).image g
  have rs : R ⊆ pool C := by
    intro h hh
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hh
    exact hg _ hu
  have inj : Set.InjOn (tr C) ↑R := by
    intro f hf h hh e
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hf
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hh
    rw [eg _ hu,eg _ hv] at e
    rw [e]
  have rc : R.card = (pat C).card := by
    apply card_image_of_injOn
    intro u hu v hv e
    exact (eg _ hu).symm.trans ((congrArg (tr C) e).trans (eg _ hv))
  have pos : 0 < (R.card : ℝ) := by
    rw [rc]
    exact_mod_cast (ne.image (tr C)).card_pos
  let w := fun h => if h ∈ R then (R.card : ℝ)⁻¹ else 0
  refine ⟨w,fun h _ => by unfold w;split <;> positivity,?_,?_⟩
  · rw [←sum_subset (f:=w) rs (by intro x _ hx; simp [w,hx])]
    rw [sum_congr rfl (g:=fun _ => (R.card:ℝ)⁻¹) (by intro x hx; simp [w,hx])]
    simp [pos.ne']
  intro p hp
  let T := insert p C
  let P := fun u : Finset (X × Bool) => p ∈ u
  let B := R.filter (fun h => h p.1 ≠ p.2)
  have rest (h : X → Bool) : tr T h ∩ C = tr C h := by
    ext a
    simp [tr,T]
    tauto
  have bad : B.card ≤ ((pat T).filter (fun u => ¬ P u)).card := by
    apply card_le_card_of_injOn (tr T)
    · intro h hh
      obtain ⟨hr,he⟩ := mem_filter.mp hh
      have hpool : h ∈ pool T := by
        obtain ⟨_,i,U,hsu,e,hm,fit⟩ := mem_filter.mp (rs hr)
        exact mem_filter.mpr ⟨mem_univ _,i,U,hsu.trans (subset_insert _ _),e,hm,fit⟩
      exact mem_filter.mpr ⟨mem_image_of_mem (tr T) hpool,by simp [P,tr,he]⟩
    · intro f hf h hh e
      apply inj (mem_filter.mp hf).1 (mem_filter.mp hh).1
      rw [←rest,←rest,e]
  have good : ((pat C).filter (fun u => ¬forced C p u)).card ≤ ((pat T).filter P).card := by
    have s : (pat C).filter (fun u => ¬forced C p u) ⊆
        ((pat T).filter P).image (fun u => u ∩ C) := by
      intro u hu
      have hf := (mem_filter.mp hu).2
      unfold forced at hf
      push Not at hf
      obtain ⟨h,he,eq,ok⟩ := hf
      exact mem_image.mpr ⟨tr T h,mem_filter.mpr ⟨mem_image_of_mem (tr T) he,
        by simp [P,tr,T,ok]⟩,(rest h).trans eq⟩
    exact (card_le_card s).trans card_image_le
  have a := card_filter_add_card_filter_not (s:=pat C) (forced C p)
  have b := card_filter_add_card_filter_not (s:=pat T) P
  have c := nope p hp
  have d : 32 * (pat T).card ≤ 33 * (pat C).card := hs p hp
  have ct : 8 * B.card ≤ R.card := by omega
  have ce : (8:ℝ) * B.card ≤ R.card := by exact_mod_cast ct
  calc
    _ = ∑ h ∈ B, (R.card : ℝ)⁻¹ := by
      rw [←sum_subset (s₁:=B) (s₂:=pool C) (f:=fun h => if h p.1 = p.2 then 0 else w h)
        ((filter_subset _ R).trans rs) (by
          intro h _ hn
          by_cases e : h p.1 = p.2
          · simp [e]
          · have hh : h ∉ R := fun t => hn (mem_filter.mpr ⟨t,e⟩)
            simp [e,w,hh])]
      apply sum_congr rfl
      intro h hh
      obtain ⟨hr,e⟩ := mem_filter.mp hh
      simp [e,w,hr]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,←div_eq_mul_inv,div_le_div_iff₀ pos (by norm_num)]
      linarith
