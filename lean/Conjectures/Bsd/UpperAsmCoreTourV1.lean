import Mathlib
import Conjectures.Bsd.ClosureUpperAssemblyCoreV1

theorem Conjectures.Bsd.UpperAsmCoreTourV1 : (Conjectures.Bsd.UpperAssemblyCoreV1.AsmCoreTourProp) := by
  intro I E _ _ L r S θ G R χ K j α Swell Echo Prize score dotBill echoBill prizeVal hn he hp ledger
  letI : Swell.NeBot := hn
  obtain ⟨b,hb,ha⟩ := (he.and hp).exists
  obtain ⟨h, hd, hf, hv⟩ := ledger b hb ha
  refine ⟨?_⟩
  rw [mul_sub]
  linarith only [h,hd,hf,hv]
