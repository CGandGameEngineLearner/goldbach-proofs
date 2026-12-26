import Conjectures.TriangleLogSaving.Oh04.DimValid

/-! Two strictly positive signals on three atoms, with equal total mass,
can differ in their squared readings only on cuts isolating the first atom. -/
namespace OI
open OE Finset
open scoped Classical

namespace Probe

private def pt (x : ℕ) (a : ℝ) (i : ℕ) : ℝ := if i = x then a else 0

private lemma read_pt {x : ℕ} (hx : x ∈ D) (U : Finset ℕ) (a : ℝ) :
    lin U (pt x a) = if x ∈ U then -a else a := by
  rw [lin,sum_eq_single_of_mem x hx]
  · simp [pt]
  intro i _ hi
  simp [pt,hi]

private lemma read_add (U : Finset ℕ) (f g : ℕ → ℝ) :
    lin U (f+g) = lin U f + lin U g := by
  simp only [lin,Pi.add_apply,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split <;> ring

private def w (x y z : ℕ) (a b : ℝ) := pt x a + pt y b + pt z 1

variable {x y z : ℕ}

private lemma active (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : ok (w x y z a b) := by
  constructor
  · intro i _
    simp only [w,pt,Pi.add_apply]
    split_ifs <;> linarith
  have hu : ({x,y,z} : Finset ℕ) ⊆ D.filter (fun i => 0 < w x y z a b i) := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact mem_filter.mpr ⟨hx,by simp [w,pt,hxy,hxz,ha]⟩
    · exact mem_filter.mpr ⟨hy,by simp [w,pt,Ne.symm hxy,hyz,hb]⟩
    · exact mem_filter.mpr ⟨hz,by simp [w,pt,Ne.symm hxz,Ne.symm hyz]⟩
  have hc : ({x,y,z} : Finset ℕ).card = 3 := by simp [hxy,hxz,hyz]
  exact hc.ge.trans (card_le_card hu)

private lemma agree (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D)
    (U : Finset ℕ) (hn : ¬(sep U x y ∧ sep U x z)) :
    (lin U (w x y z 1 3))^2 = (lin U (w x y z 2 2))^2 := by
  simp only [w,read_add,read_pt hx,read_pt hy,read_pt hz]
  by_cases a : x ∈ U <;> by_cases b : y ∈ U <;> by_cases c : z ∈ U <;>
    norm_num [sep,a,b,c] at hn <;> norm_num [a,b,c]

lemma separate {H : Finset (Finset ℕ)} (h : Recover H)
    (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (E : Finset ℕ) (hE : E ∈ H) :
    ∃ U ∈ H.erase E, sep U x y ∧ sep U x z := by
  by_contra hno
  have hn : ∀ U ∈ H.erase E, ¬(sep U x y ∧ sep U x z) :=
    fun U hu hh => hno ⟨U,hu,hh⟩
  have he := h E hE (w x y z 1 3) (w x y z 2 2)
    (active hx hy hz hxy hxz hyz (by norm_num) (by norm_num))
    (active hx hy hz hxy hxz hyz (by norm_num) (by norm_num))
    (fun U hu => agree hx hy hz U (hn U hu)) x hx
  norm_num [w,pt,hxy,hxz] at he

end Probe

theorem required {H : Finset (Finset ℕ)} (sub : old ⊆ H) (size : H.card = 175)
    (small : ∀ U ∈ H, U.card ≤ 85) (hd : ∀ U ∈ H, U ⊆ OE.D)
    (h : Recover H) {x y z : ℕ} (hx : x ∈ OE.D) (hy : y ∈ OE.D) (hz : z ∈ OE.D)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (cnt : (old.filter fun U => sep U x y ∧ sep U x z).card ≤ 1) :
    ∃ U ∈ H, U ∈ pool ∧ sep U x y ∧ sep U x z := by
  let J := old.filter fun U => sep U x y ∧ sep U x z
  have he : ∃ E ∈ H, ∀ V ∈ J, V = E := by
    rcases J.eq_empty_or_nonempty with he|⟨E,he⟩
    · obtain ⟨E,hE⟩ := card_pos.mp (show 0 < H.card by omega)
      exact ⟨E,hE,by simp [he]⟩
    exact ⟨E,sub (mem_filter.mp he).1,fun _ hv => card_le_one.mp cnt _ hv _ he⟩
  obtain ⟨E,hE,he⟩ := he
  obtain ⟨U,hu,hsep⟩ := Probe.separate h hx hy hz hxy hxz hyz E hE
  obtain ⟨hne,hu⟩ := mem_erase.mp hu
  have hn : U ∉ old := fun ho => hne (he _ (mem_filter.mpr ⟨ho,hsep⟩))
  have hp : U.Nonempty := by
    by_cases hy' : y ∈ U
    · exact ⟨y,hy'⟩
    exact ⟨x,hsep.1.mpr hy'⟩
  have hv := valid_weak (h.valid size) (insert_subset hu sub)
  exact ⟨U,hu,mem_filter.mpr ⟨mem_powerset.mpr (hd U hu),hp,small U hu,hn,hv⟩,hsep⟩

end OI
