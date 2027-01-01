import Conjectures.TriangleLogSaving.Gz02

-- Uses the rigidity theorem of @rtchou67 in f3746bc, L-triangle-log-saving-gz02.

theorem Conjectures.TriangleLogSaving.Gj07 : (open scoped Classical in
let I : Finset ℕ := Finset.Ico 256 512
let B := I.filter fun x => (1024-x).Prime
let R := fun (V : Finset ℕ) (d : ℕ) => (V.filter fun x => x+d ∈ V).card
∀ a h : ℕ, a < h → ∀ S T : Finset ℕ, S ⊆ B → S ∪ T ⊆ Finset.Icc a h →
 a ∈ S → h ∈ S → a ∈ T → h ∈ T → 22 ≤ S.card → S.card = T.card →
 S ≠ T → T ≠ S.image (fun x => a+h-x) →
 (∀ d ∈ Finset.Icc 1 255, R S d = R T d) →
 let F := (Finset.Icc a h).filter fun x => x-a ≤ 38 ∨ h-x ≤ 38
 S.card ≤ 25 ∧ (S ∩ F ≠ T ∩ F) ∧ ((S.image fun x => a+h-x) ∩ F ≠ T ∩ F)) := by
  intro I B R a h ah S T sb sub sa sh ta th sm st ne rev d
  exfalso
  have ispan (i : ℕ) (hi : i ∈ S) := Finset.mem_Icc.mp (sub (Finset.mem_union_left _ hi))
  have tspan (i : ℕ) (hi : i ∈ T) := Finset.mem_Icc.mp (sub (Finset.mem_union_right _ hi))
  have ti : T ⊆ I := by
    have a1 := Finset.mem_Ico.mp (Finset.mem_filter.mp (sb sa)).1
    have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp (sb sh)).1
    intro i hi
    have hh := tspan i hi
    exact Finset.mem_Ico.mpr ⟨a1.1.trans hh.1, lt_of_le_of_lt hh.2 h1.2⟩
  obtain ⟨c, e, he, heq⟩ := Conjectures.TriangleLogSaving.Gz02 S T sb ti sm st d
  obtain ⟨u, hu, eu⟩ := (heq _).mp ⟨a,sa,rfl⟩
  obtain ⟨v, hv, ev⟩ := (heq _).mp ⟨h,sh,rfl⟩
  have uh := tspan u hu
  have vh := tspan v hv
  rcases he with rfl | rfl
  · simp only [one_mul] at eu ev heq
    have hc : c = 0 := by omega
    apply ne
    ext y
    constructor
    · intro hy
      obtain ⟨z,hz,hzy⟩ := (heq (y : ℤ)).mp ⟨y,hy,by omega⟩
      exact (show z = y by omega) ▸ hz
    · intro hy
      obtain ⟨z,hz,hzy⟩ := (heq (y : ℤ)).mpr ⟨y,hy,rfl⟩
      exact (show z = y by omega) ▸ hz
  · have hc : c = (a : ℤ) + h := by omega
    apply rev
    ext y
    rw [Finset.mem_image]
    constructor
    · intro hy
      obtain ⟨z,hz,hzy⟩ := (heq (y : ℤ)).mpr ⟨y,hy,rfl⟩
      exact ⟨z,hz,by omega⟩
    · rintro ⟨z,hz,rfl⟩
      have zh := ispan z hz
      obtain ⟨q,hq,hqz⟩ := (heq ((↑(a+h-z : ℕ)) : ℤ)).mp ⟨z,hz,by omega⟩
      exact (show q = a + h - z by omega) ▸ hq
