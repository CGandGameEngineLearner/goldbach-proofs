import Mathlib

theorem Conjectures.PaperProblems.MarkelDistinctCentralizerNeTop : (
∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → (∃ z : G, z ≠ 1) → ∀ z : G, z ≠ 1 → Subgroup.centralizer ({z} : Set G) ≠ ⊤
) := by
  intro G _ _ h _ z hz ht
  have hc (g : G) (a : ∀ x : G, Commute x g) :
      Nat.card (ConjClasses.mk g).carrier = 1 := by
    apply Nat.card_eq_one_iff_exists.mpr
    refine ⟨⟨g, ConjClasses.mem_carrier_iff_mk_eq.mpr rfl⟩, ?_⟩
    rintro ⟨y,hy⟩
    obtain ⟨u,hu⟩ := ConjClasses.mk_eq_mk_iff_isConj.mp
      (ConjClasses.mem_carrier_iff_mk_eq.mp hy)
    apply Subtype.ext
    exact mul_left_cancel (hu.trans (a u.val).eq.symm)
  apply hz
  apply isConj_one_right.mp
  apply ConjClasses.mk_eq_mk_iff_isConj.mp
  apply h
  rw [hc 1 (fun x => Commute.one_right x), hc z]
  exact fun x => Subgroup.mem_centralizer_singleton_iff.mp (ht.symm ▸ Subgroup.mem_top x)

