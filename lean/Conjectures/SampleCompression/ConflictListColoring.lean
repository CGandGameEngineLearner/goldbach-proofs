import Mathlib



theorem Conjectures.SampleCompression.ConflictListColoring : (by
  classical
  let real (X : Type) (H : Set (X → Bool)) (S : Finset (X × Bool)) : Prop :=
    ∃ h ∈ H, ∀ x b, (x,b) ∈ S → h x = b
  let comp (X : Type) (H : Set (X → Bool)) (k : ℕ) : Prop :=
    ∃ (enc : Finset (X × Bool) → Finset (X × Bool)) (dec : Finset (X × Bool) → X → Bool),
      ∀ S, real X H S → enc S ⊆ S ∧ (enc S).card ≤ k ∧
        ∀ x b, (x,b) ∈ S → dec (enc S) x = b
  exact ∀ (X : Type) [Fintype X] (H : Set (X → Bool)) (k : ℕ),
    let adj := fun S R : Finset (X × Bool) =>
      ∃ x b c, (x,b) ∈ S ∧ (x,c) ∈ R ∧ b ≠ c
    let allowed := fun S T : Finset (X × Bool) => T ⊆ S ∧ T.card ≤ k
    let good := fun (F : Finset (Finset (X × Bool)))
        (e : Finset (X × Bool) → Finset (X × Bool)) =>
      (∀ S ∈ F, allowed S (e S)) ∧
      ∀ S ∈ F, ∀ R ∈ F, adj S R → e S ≠ e R
    ¬ comp X H k ↔
      ∃ F : Finset (Finset (X × Bool)), F.Nonempty ∧ (∀ S ∈ F, real X H S) ∧
        ∀ S ∈ F, (∃ e, good (F.erase S) e) ∧
          ∀ e, good (F.erase S) e → ∀ T, allowed S T →
            ∃ R ∈ F.erase S, adj S R ∧ e R = T) := by
  classical
  intro real₀ comp X _ H k adj allowed good
  let real (S : Finset (X × Bool)) := ∃ h ∈ H, ∀ x b, (x,b) ∈ S → h x = b
  constructor
  · intro h
    let A := Finset.univ.filter real
    let bad := Finset.univ.filter fun F => F ⊆ A ∧ ¬ ∃ e, good F e
    have mem : A ∈ bad := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.Subset.refl _, ?_⟩
      rintro ⟨e,he⟩
      let d (T : Finset (X × Bool)) (x : X) :=
        decide (∃ R ∈ A, e R = T ∧ (x,true) ∈ R)
      apply h
      refine ⟨e,d,fun S hs => ?_⟩
      have ha : S ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩
      refine ⟨(he.1 S ha).1,(he.1 S ha).2,?_⟩
      rintro x (_|_) hx
      · apply decide_eq_false
        rintro ⟨R,hR,eq,b⟩
        exact he.2 S ha R hR ⟨x,false,true,hx,b,by decide⟩ eq.symm
      · exact decide_eq_true ⟨S,ha,rfl,hx⟩
    obtain ⟨F,hF,small⟩ := Finset.exists_min_image bad Finset.card ⟨A,mem⟩
    obtain ⟨sub,no⟩ := (Finset.mem_filter.mp hF).2
    have ne : F.Nonempty := by
      by_contra! he
      apply no
      refine ⟨id,?_⟩
      simp [good, he]
    refine ⟨F,ne,fun S hs => (Finset.mem_filter.mp (sub hs)).2,?_⟩
    intro S hs
    constructor
    · by_contra e
      exact (Finset.card_erase_lt_of_mem hs).not_ge
        (small (F.erase S) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.erase_subset _ _).trans sub,e⟩))
    intro e he T ht
    by_contra none
    let g := fun R => if R = S then T else e R
    have clash (R) (hr : R ≠ S) (hf : R ∈ F) (a : adj S R) : e R ≠ T :=
      fun eq => none ⟨R,Finset.mem_erase.mpr ⟨hr,hf⟩,a,eq⟩
    apply no
    refine ⟨g,?_,?_⟩
    · intro R hr
      by_cases eq : R = S
      · simpa [g,eq] using ht
      · simpa [g,eq] using he.1 R (Finset.mem_erase.mpr ⟨eq,hr⟩)
    intro R hr U hu a
    by_cases er : R = S
    · subst R
      by_cases eu : U = S
      · subst U
        obtain ⟨f,_,hf⟩ := (Finset.mem_filter.mp (sub hs)).2
        obtain ⟨x,b,c,hb,hc,nb⟩ := a
        exact (nb ((hf _ _ hb).symm.trans (hf _ _ hc))).elim
      simpa [g,eu] using (clash U eu hu a).symm
    by_cases eu : U = S
    · subst U
      obtain ⟨x,b,c,hb,hc,nb⟩ := a
      simpa [g,er] using clash R er hr ⟨x,c,b,hc,hb,nb.symm⟩
    simpa [g,er,eu] using he.2 R (Finset.mem_erase.mpr ⟨er,hr⟩)
      U (Finset.mem_erase.mpr ⟨eu,hu⟩) a
  · rintro ⟨F,⟨S,hS⟩,r,b⟩ ⟨e,d,hd⟩
    have valid (R) (hr : R ∈ F) := hd R (r R hr)
    have sep (R U) (hr : R ∈ F) (hu : U ∈ F) (a : adj R U) : e R ≠ e U := by
      rintro eq
      obtain ⟨x,i,j,hi,hj,ne⟩ := a
      have h := (valid R hr).2.2 x i hi
      rw [eq] at h
      exact ne (h.symm.trans ((valid U hu).2.2 x j hj))
    have g : good (F.erase S) e := by
      refine ⟨?_, fun R hr U hu => sep R U (Finset.mem_of_mem_erase hr) (Finset.mem_of_mem_erase hu)⟩
      intro R hr
      have v := valid R (Finset.mem_of_mem_erase hr)
      exact ⟨v.1,v.2.1⟩
    obtain ⟨R,hr,a,eq⟩ := (b S hS).2 e g (e S) ⟨(valid S hS).1,(valid S hS).2.1⟩
    exact sep S R hS (Finset.mem_of_mem_erase hr) a eq.symm
