import Conjectures.TriangleLogSaving.Pa05.OV.Counts
import Conjectures.TriangleLogSaving.Pa05.OV.Witness0
import Conjectures.TriangleLogSaving.Pa05.OV.Witness1
import Conjectures.TriangleLogSaving.Pa05.OV.Witness2
import Conjectures.TriangleLogSaving.Pa05.OV.Witness3
import Conjectures.TriangleLogSaving.Pa05.OV.Witness4
import Conjectures.TriangleLogSaving.Pa05.OV.Witness5
import Conjectures.TriangleLogSaving.Pa05.OV.Witness6
import Conjectures.TriangleLogSaving.Pa05.OV.Witness7
import Conjectures.TriangleLogSaving.Pa05.OV.Witness8
import Conjectures.TriangleLogSaving.Pa05.OV.Witness9
import Conjectures.TriangleLogSaving.Pa05.OV.Witness10

/- SPDX-License-Identifier: Apache-2.0
Adapted from lausegeorge, Nx01, goldbach-proofs,
commit 88b09b7f12c5d2683f88a6d290bc242fe1374961.
Modified for OV01 with 181 rows and ten null relations. -/

namespace XFour
open Finset

lemma checked (n : ℕ) (hn : n < 682) : Attains n := by
  by_cases h0 : n < 62
  · have q := piece0 ⟨n-0,by omega⟩
    change Attains (0+(n-0)) at q
    rwa [show 0+(n-0) = n by omega] at q
  by_cases h62 : n < 124
  · have q := piece62 ⟨n-62,by omega⟩
    change Attains (62+(n-62)) at q
    rwa [show 62+(n-62) = n by omega] at q
  by_cases h124 : n < 186
  · have q := piece124 ⟨n-124,by omega⟩
    change Attains (124+(n-124)) at q
    rwa [show 124+(n-124) = n by omega] at q
  by_cases h186 : n < 248
  · have q := piece186 ⟨n-186,by omega⟩
    change Attains (186+(n-186)) at q
    rwa [show 186+(n-186) = n by omega] at q
  by_cases h248 : n < 310
  · have q := piece248 ⟨n-248,by omega⟩
    change Attains (248+(n-248)) at q
    rwa [show 248+(n-248) = n by omega] at q
  by_cases h310 : n < 372
  · have q := piece310 ⟨n-310,by omega⟩
    change Attains (310+(n-310)) at q
    rwa [show 310+(n-310) = n by omega] at q
  by_cases h372 : n < 434
  · have q := piece372 ⟨n-372,by omega⟩
    change Attains (372+(n-372)) at q
    rwa [show 372+(n-372) = n by omega] at q
  by_cases h434 : n < 496
  · have q := piece434 ⟨n-434,by omega⟩
    change Attains (434+(n-434)) at q
    rwa [show 434+(n-434) = n by omega] at q
  by_cases h496 : n < 558
  · have q := piece496 ⟨n-496,by omega⟩
    change Attains (496+(n-496)) at q
    rwa [show 496+(n-496) = n by omega] at q
  by_cases h558 : n < 620
  · have q := piece558 ⟨n-558,by omega⟩
    change Attains (558+(n-558)) at q
    rwa [show 558+(n-558) = n by omega] at q
  by_cases h620 : n < 682
  · have q := piece620 ⟨n-620,by omega⟩
    change Attains (620+(n-620)) at q
    rwa [show 620+(n-620) = n by omega] at q
  omega

lemma accounted {T : Finset ℕ} (h : T ∈ catalog) : T ⊆ I ∧ (T.card = 2 ∨ T.card = 3) := by
  obtain ⟨n,hn,rfl⟩ := mem_image.mp h
  have hc := (TableSize.allTest n (mem_range.mp hn)).2
  exact ⟨(checked n (mem_range.mp hn)).2.1,by rw [hc,TableSize.band]; split <;> simp⟩

end XFour
