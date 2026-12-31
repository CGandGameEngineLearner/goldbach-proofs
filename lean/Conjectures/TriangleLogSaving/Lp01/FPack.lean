import Conjectures.TriangleLogSaving.Lp01.FAvoid
import Conjectures.TriangleLogSaving.Lp01.PSheet

namespace LP01
open Finset

namespace Families

private lemma equal_card {B Y : Finset ℕ} (hb : B ⊆ A) (hy : Y ⊆ A)
    (hs : same B Y) : B.card = Y.card := by
  have hc := hs 1 (mem_Icc.mpr ⟨le_rfl, by decide⟩)
  simp only [one_dvd, filter_true, row_count hb, row_count hy] at hc
  omega

private lemma cross_count {Y : Finset ℕ} {i : Fin 4} (h : Y = CS i ∨ Y = CT i) :
    Y.card = 70 + i.val := by
  rcases h with rfl|rfl
  · exact (cross_size i).1
  · exact (cross_size i).2

lemma outside {Y : Finset ℕ} (hy : Y.card = 323) : Y ∉ family := by
  intro h
  rcases mem_family h with h|⟨i,h⟩
  · have := cube_size h
    omega
  · have := cross_count h
    omega

lemma enough (hu : ok (cube S T) probes) (hf : ∀ Y ∈ family, Y ⊆ A)
    (he : ∀ i, ∀ B Y : Finset ℕ, B ⊆ A → Y ⊆ A → same B Y →
      (b B (w i) = b Y (w i) ↔ p B (probe i) = p Y (probe i))) :
    ok family probes := by
  intro B hb Y hy hs hread
  have heq := equal_card (hf B hb) (hf Y hy) hs
  have hval (i : Fin 12) : p B (probe i) = p Y (probe i) :=
    (he i B Y (hf B hb) (hf Y hy) hs).mp (hread _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩))
  rcases mem_family hb with h|⟨i,h⟩ <;> rcases mem_family hy with k|⟨j,k⟩
  · exact hu _ h _ k hs hread
  · have := cube_size h
    have := cross_count k
    omega
  · have := cross_count h
    have := cube_size k
    omega
  · have ha := cross_count h
    have hb' := cross_count k
    have : j = i := Fin.ext (by omega)
    subst j
    obtain ⟨r,hr⟩ := cross_read i
    rcases h with rfl|rfl <;> rcases k with rfl|rfl
    · rfl
    · exact (hr (hval r)).elim
    · exact (hr (hval r).symm).elim
    · rfl

lemma family_bound (h : (cube S T).card ≤ 4096) : family.card ≤ 4692 := by
  have hs : (univ.image CS).card ≤ 4 := card_image_le.trans (by simp)
  have ht : (univ.image CT).card ≤ 4 := card_image_le.trans (by simp)
  unfold family
  have h1 := card_union_le (univ.image CS) (univ.image CT)
  have h2 := card_union_le (cube S T) (univ.image CS ∪ univ.image CT)
  omega

end Families

open Families

theorem pack
    (he : ∀ i, ∀ B Y : Finset ℕ, B ⊆ A → Y ⊆ A → same B Y →
      (b B (w i) = b Y (w i) ↔ p B (probe i) = p Y (probe i)))
    (hr : ∀ i, S i ⊆ A ∧ T i ⊆ A ∧ same (S i) (T i) ∧ G (S i) = G (T i)+1)
    (hc : ∀ i, CS i ⊆ A ∧ CT i ⊆ A ∧ same (CS i) (CT i) ∧ G (CS i) = G (CT i)+1)
    (ho : ES ⊆ A ∧ ET ⊆ A ∧ same ES ET ∧ G ES = G ET + 2) :
    ∃ F : Finset (Finset ℕ), F.card ≤ 4692 ∧ (∀ Y ∈ F, Y ⊆ A) ∧
      (∀ J : Finset ℕ, J ⊆ A → J.card ≤ 12 →
        ∃ Y ∈ F, ∃ B ∈ F, same Y B ∧ Y ∩ J = B ∩ J ∧ G Y ≠ G B) ∧
      (∀ U : Finset ℕ, U ⊆ I → ok F U → 12 ≤ U.card) ∧
      ok F probes ∧
      ∃ B Y : Finset ℕ, B ⊆ A ∧ Y ⊆ A ∧ B ∉ F ∧ Y ∉ F ∧ same B Y ∧
        (∀ i, p B (probe i) = p Y (probe i)) ∧ G B = G Y + 2 := by
  have hrow (i : Fin 12) : S i ⊆ A ∧ T i ⊆ A ∧ Disjoint (S i) (T i) ∧
      same (S i) (T i) ∧ G (S i) = G (T i) + 1 :=
    ⟨(hr i).1,(hr i).2.1,apart i,(hr i).2.2⟩
  obtain ⟨hsize,hsub,hmin,hok⟩ := cube_spec S T he hrow separate xS zS
  have hf : ∀ Y ∈ family, Y ⊆ A := by
    intro Y h
    rcases mem_family h with h|⟨i,rfl|rfl⟩
    · exact hsub _ h
    · exact (hc i).1
    · exact (hc i).2.1
  refine ⟨family, family_bound hsize, hf, fun J _ => avoidance hrow hc J, ?_,
    enough hok hf he, ES, ET, ho.1, ho.2.1, outside escape_size.1,
    outside escape_size.2, ho.2.2.1, outside_read, ho.2.2.2⟩
  intro U hu h
  exact hmin U hu (fun B hb Y hy => h B (cube_in hb) Y (cube_in hy))

end LP01
