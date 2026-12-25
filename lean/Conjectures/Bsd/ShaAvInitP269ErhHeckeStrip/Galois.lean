import Conjectures.EmberEdisonNumberTheory.OaiErhArtinContinuation.Artin.Defs
import Conjectures.Bsd.ShaAvInitP269ErhHeckeStrip.ArithGalois
import Conjectures.Bsd.ShaAvInitP269ErhHeckeStrip.ArithLocal
import Conjectures.Bsd.ShaAvInitP269ErhHeckeStrip.ArithCFT

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Conjectures.EmberEdisonNumberTheory.OaiErhArtinContinuation.Artin.Galois
in goldbach-proofs at a0ed1e273b, based on OpenAI/math at 0a7d702ba7.
Uses the BSD algebraic closure definition. Unneeded results omitted.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation NumberField Arith

variable {k : Type} [Field k] {K L : IntermediateField ℚ ℂ}

theorem isOpenMap_inclusion_GK [NumberField L] (h : K ≤ L) :
    IsOpenMap (Subgroup.inclusion (GK_antitone h)) :=
  (isOpen_GK L).isOpenMap_subtype_val.subtype_mk _

namespace Artin

variable (A : Artin k (GK K))

abbrev res (h : K ≤ L) : Artin k (GK L) :=
  A.comp (Subgroup.inclusion (GK_antitone h)) (continuous_subtype_val.subtype_mk _)

variable [NumberField K]

abbrev ind (h : L ≤ K) : Artin k (GK L) :=
  A.coind (Subgroup.inclusion (GK_antitone h)) (isOpenMap_inclusion_GK h)

end Artin

namespace Arith.CFT.Char

variable {G : Type} [Group G] [TopologicalSpace G] (χ : CFT.Char G)

abbrev toArtin : Artin qbar G where
  V := qbar
  ρ := (algebraMap qbar (Module.End qbar qbar)).toMonoidHom.comp χ.toMonoidHom
  isOpen_ker := by
    convert χ.isOpen_ker using 1
    ext
    simp

@[simp] theorem toArtin_dim : χ.toArtin.dim = 1 :=
  Module.finrank_self _

@[simp] theorem toArtin_ker : χ.toArtin.ρ.ker = χ.ker := by
  ext g
  change algebraMap qbar (Module.End qbar (↥qbar)) (χ g) = 1 ↔ χ g = 1
  simp

@[simp] theorem toArtin_character : χ.toArtin.character = χ := by
  funext g
  change LinearMap.trace qbar (↥qbar) (χ g • 1) = _
  simp

end Arith.CFT.Char

end OAI.NumberTheory.Transcendence
