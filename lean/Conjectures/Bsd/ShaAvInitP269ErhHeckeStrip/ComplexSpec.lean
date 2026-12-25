import Conjectures.Bsd.ShaAvInitP269ErhHeckeStrip.Complex
import Conjectures.Bsd.ShaAvInitP269ErhHeckeStrip.ArithCFT
import Conjectures.Bsd.ShaAvInitP269ErhHeckeStrip.ArithThesis
import Conjectures.Bsd.ShaAvInitP269ErhHeckeStrip.ArithGalois

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Conjectures.EmberEdisonNumberTheory.OaiErhArtinContinuation.Artin.ComplexSpec
in goldbach-proofs at a0ed1e273b, based on OpenAI/math at 0a7d702ba7.
Uses the BSD algebraic closure definition. Unneeded results omitted.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence

open Arith CFT NumberField
open scoped Classical

namespace Artin

section
variable {K : IntermediateField ℚ ℂ} [NumberField K]
  (A : Artin qbar (GK K)) (S : Finset (FinPlace K)) [ComplexTheory]

theorem complexL_spec (L) : A.IsComplexL S L ↔ L = A.complexL S :=
  (ComplexTheory.atField _).spec ..

theorem isComplexL : A.IsComplexL S (A.complexL S) :=
  (A.complexL_spec ..).mpr rfl

theorem complexL_meromorphicNFOn : MeromorphicNFOn (A.complexL S) Set.univ :=
  (A.isComplexL S).nf

theorem complexL_ne_zero {s : ℂ} (hs : 1 < s.re) : A.complexL S s ≠ 0 :=
  (ComplexTheory.atField _).ne _ _ _ hs

end

end Artin

end OAI.NumberTheory.Transcendence
