import Conjectures.TriangleLogSaving.Lp01.ProbeBase
import Conjectures.TriangleLogSaving.Lp01.PEdge

namespace LP01
open Finset

def pins : Finset ℕ := {71664, 82929, 164679, 375044, 575834, 633399, 1113749, 1170099, 3399521388, 3399824493, 3399838668, 3399855918, 3400105938, 3400125768, 3400141493, 3400180418, 3400244463}

lemma readings (hp : pins ⊆ A) (i : Fin 12) : Reading i := by
  fin_cases i
  · exact readingPair (pair_read (h := 86675647) (a := 3400180418) (c := 71664) (hp (by decide)) (hp (by decide)) (by decide) sole0).flip
  · exact readingOne (i := 1) (c := 3400141493) (by decide)
      (pair_read (h := 86725837) (a := 3400141493) (c := 82929) (hp (by decide)) (hp (by decide)) (by decide) sole1).flip
      (only_fixed only1 (mem_Icc.mpr (by decide)) 0 (by decide) (by decide))
  · exact readingOne (i := 2) (c := 164679) (by decide)
      (pair_read (h := 86704617) (a := 3400244463) (c := 164679) (hp (by decide)) (hp (by decide)) (by decide) sole2)
      (only_fixed only2 (mem_Icc.mpr (by decide)) 1 (by decide) (by decide))
  · exact readingOne (i := 3) (c := 375044) (by decide)
      (pair_read (h := 87033677) (a := 3400125768) (c := 375044) (hp (by decide)) (hp (by decide)) (by decide) sole3)
      (only_fixed only3 (mem_Icc.mpr (by decide)) 2 (by decide) (by decide))
  · exact readingOne (i := 4) (c := 3400105938) (by decide)
      (pair_read (h := 87254297) (a := 3400105938) (c := 575834) (hp (by decide)) (hp (by decide)) (by decide) sole4).flip
      (only_fixed only4 (mem_Icc.mpr (by decide)) 0 (by decide) (by decide))
  · exact readingOne (i := 5) (c := 3400141493) (by decide)
      (pair_read (h := 87276307) (a := 3400141493) (c := 633399) (hp (by decide)) (hp (by decide)) (by decide) sole5).flip
      (only_fixed only5 (mem_Icc.mpr (by decide)) 0 (by decide) (by decide))
  · exact readingOne (i := 6) (c := 375044) (by decide)
      (pair_read (h := 87303527) (a := 3399855918) (c := 375044) (hp (by decide)) (hp (by decide)) (by decide) sole6)
      (only_fixed only6 (mem_Icc.mpr (by decide)) 2 (by decide) (by decide))
  · exact readingOne (i := 7) (c := 375044) (by decide)
      (pair_read (h := 87320777) (a := 3399838668) (c := 375044) (hp (by decide)) (hp (by decide)) (by decide) sole7)
      (only_fixed only7 (mem_Icc.mpr (by decide)) 2 (by decide) (by decide))
  · exact readingOne (i := 8) (c := 375044) (by decide)
      (pair_read (h := 87334952) (a := 3399824493) (c := 375044) (hp (by decide)) (hp (by decide)) (by decide) sole8)
      (only_fixed only8 (mem_Icc.mpr (by decide)) 2 (by decide) (by decide))
  · exact readingOne (i := 9) (c := 375044) (by decide)
      (pair_read (h := 87638057) (a := 3399521388) (c := 375044) (hp (by decide)) (hp (by decide)) (by decide) sole9)
      (only_fixed only9 (mem_Icc.mpr (by decide)) 2 (by decide) (by decide))
  · exact readingOne (i := 10) (c := 3400105938) (by decide)
      (pair_read (h := 87792212) (a := 3400105938) (c := 1113749) (hp (by decide)) (hp (by decide)) (by decide) sole10).flip
      (only_fixed only10 (mem_Icc.mpr (by decide)) 0 (by decide) (by decide))
  · exact readingOne (i := 11) (c := 3400141493) (by decide)
      (pair_read (h := 87813007) (a := 3400141493) (c := 1170099) (hp (by decide)) (hp (by decide)) (by decide) sole11).flip
      (only_fixed only11 (mem_Icc.mpr (by decide)) 0 (by decide) (by decide))

theorem probe_places (hp : pins ⊆ A) :
    ∀ h ∈ probes, readAt h ⊆ A ∧ (readAt h).card = if h = w 0 then 2 else 1 := by
  have e : ∀ i, probe i ⊆ pins ∧ (probe i).card = if i = 0 then 2 else 1 := by
    decide +kernel
  intro h hh
  obtain ⟨i,-,rfl⟩ := mem_image.mp hh
  rw [readAt_eq]
  simpa only [w_inj.eq_iff] using And.intro ((e i).1.trans hp) (e i).2

theorem read_using (hp : pins ⊆ A) : ∀ h ∈ probes, ∀ S T : Finset ℕ,
    S ⊆ A → T ⊆ A → same S T →
    (b S h = b T h ↔ p S (readAt h) = p T (readAt h)) := by
  intro h hh
  obtain ⟨i,-,rfl⟩ := mem_image.mp hh
  rw [readAt_eq]
  exact readings hp i

end LP01
