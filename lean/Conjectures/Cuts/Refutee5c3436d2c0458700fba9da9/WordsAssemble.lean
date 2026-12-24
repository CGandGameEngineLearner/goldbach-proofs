import Conjectures.Cuts.Refutee5c3436d2c0458700fba9da9.WordsExpansion

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Luo–Wu, arXiv:2612.38255 (2026).
-/

/-!
# Kriesell degree-two counterexample: Lemma 2.2 from the word construction

A `WordConstruction P` (the output of Lemmas 4.1–4.3) gives a `WordFamily P` (Lemma 2.2):
(W1) and (W2) are fields of the construction, and (W3) is Proposition 4.5, proved in
`WordsExpansion`.
-/

namespace Conjectures.Mathoverflow.KriesellDegreeTwo

variable {P : Params}

/-- **Lemma 2.2** of Luo–Wu, from the words of Section 4. -/
def wordFamilyOfConstruction (C : WordConstruction P) : WordFamily P where
  w := C.w
  mem_Yset := C.mem_Yset
  two_le_length := C.two_le_length
  ne_succ := C.ne_succ
  priv := C.priv
  Ldes := C.Ldes
  Ldes_subset := C.Ldes_subset
  card_Ldes := C.card_Ldes
  adjSet_Ldes := C.adjSet_Ldes
  w3_small := fun _ hL h40 => C.w3_small hL h40
  w3_mid := fun _ hL h41 hm hexc => C.w3_mid hL h41 hm hexc
  w3_large := fun _ hL h1 h2 => C.w3_large hL h1 h2
  w3_full := fun _ hL hm => C.w3_full hL hm

theorem wordFamilyOfConstruction_w (C : WordConstruction P) :
    (wordFamilyOfConstruction C).w = C.w := rfl

theorem wordFamilyOfConstruction_Ldes (C : WordConstruction P) :
    (wordFamilyOfConstruction C).Ldes = C.Ldes := rfl

/-- A word construction for `P` gives a word family for `P`. -/
theorem exists_wordFamily_of_construction (h : Nonempty (WordConstruction P)) :
    Nonempty (WordFamily P) :=
  h.elim fun C => ⟨wordFamilyOfConstruction C⟩

end Conjectures.Mathoverflow.KriesellDegreeTwo
