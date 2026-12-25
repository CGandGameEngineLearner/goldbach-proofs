import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.Frobenius
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Conjectures.Bsd.ShaAvInitP269ErhHeckeStrip.ArithLocal2
import Conjectures.Bsd.ShaAvInitP269ErhHeckeStrip.ArithAdele

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithCFT
in goldbach-proofs at a0ed1e273b, based on OpenAI/math at 0a7d702ba7.
Uses the BSD algebraic closure definition. Unneeded results omitted.
-/

/- OAI/NumberTheory/Transcendence/Arith/CFT/Char.lean -/
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT

open Filter Topology

/- Character into `qbar` with open kernel. -/
structure Char (G : Type*) [Group G] [TopologicalSpace G] extends G →* qbar where
  isOpen_ker : IsOpen (toMonoidHom.ker : Set G)

/- A (finite order, continuous) character of the absolute Galois group. -/
abbrev GalChar (K : IntermediateField ℚ ℂ) := Char (GK K)

namespace Char

variable {G H : Type*} [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H]

lemma injective_toMonoidHom : Function.Injective (toMonoidHom (G := G)) := by
  rintro ⟨_,_⟩ ⟨_,_⟩ rfl; rfl

instance : FunLike (Char G) G qbar where
  coe χ := χ.toMonoidHom
  coe_injective _ _ h := injective_toMonoidHom (DFunLike.coe_injective h)

instance : MonoidHomClass (Char G) G qbar where
  map_one χ := map_one χ.toMonoidHom
  map_mul χ := map_mul χ.toMonoidHom

variable (χ : Char G)

@[simp] lemma coe_toMonoidHom : (χ.toMonoidHom : G → qbar) = χ := rfl

lemma ext {χ ψ : Char G} (h : ∀ g, χ g = ψ g) : χ = ψ :=
  DFunLike.ext _ _ h

/- Character valued in units. -/
def toUnits : G →* (↥qbar)ˣ := χ.toMonoidHom.toHomUnits

@[simp] lemma coe_toUnits (g : G) : (χ.toUnits g : qbar) = χ g := rfl

@[simp] lemma ker_toUnits : χ.toUnits.ker = χ.ker := by
  ext; simp [Units.ext_iff]

@[simp] lemma ne_zero (g : G) : χ g ≠ 0 := (χ.toUnits g).ne_zero

lemma mem_ker {g : G} : g ∈ χ.ker ↔ χ g = 1 := Iff.rfl

/- Pull back a character along a continuous homomorphism. -/
def comp (f : H →* G) (hf : Continuous f) : Char H where
  toMonoidHom := χ.toMonoidHom.comp f
  isOpen_ker := χ.isOpen_ker.preimage hf

variable [IsTopologicalGroup G]

lemma locallyConstant_aux {M : Type*} [MulOneClass M] (χ : G →* M)
    (h : IsOpen (χ.ker : Set G)) : IsLocallyConstant χ := by
  refine (IsLocallyConstant.iff_exists_open _).mpr fun x =>
    ⟨_, h.preimage (continuous_const (y := x⁻¹) |>.mul continuous_id), ?_, fun x' hx => ?_⟩
  · change x⁻¹ * x ∈ χ.ker
    simp
  · change χ (x⁻¹ * x') = 1 at hx
    calc χ x' = χ (x * (x⁻¹ * x')) := by simp
         _ = χ x := by rw [map_mul, hx, mul_one]

lemma locallyConstant : IsLocallyConstant χ :=
  locallyConstant_aux χ.toMonoidHom χ.isOpen_ker

instance : One (Char G) := ⟨⟨1, by simp⟩⟩

instance : Mul (Char G) :=
  ⟨fun χ ψ => ⟨χ.toMonoidHom * ψ.toMonoidHom, (χ.locallyConstant.mul ψ.locallyConstant) {1}⟩⟩

instance : Inv (Char G) :=
  ⟨fun χ => ⟨(invMonoidHom : qbar →* qbar).comp χ.toMonoidHom, χ.locallyConstant.inv {1}⟩⟩

omit [IsTopologicalGroup G] in
@[simp] lemma one_apply (g : G) : (1 : Char G) g = 1 := rfl
@[simp] lemma mul_apply (ψ : Char G) (g : G) : (χ * ψ) g = χ g * ψ g := rfl
@[simp] lemma inv_apply (g : G) : (χ⁻¹) g = (χ g)⁻¹ := rfl

instance : CommGroup (Char G) where
  mul_assoc _ _ _ := ext fun _ => mul_assoc ..
  one_mul _ := ext fun _ => one_mul _
  mul_one _ := ext fun _ => mul_one _
  inv_mul_cancel χ := ext fun g => inv_mul_cancel₀ (χ.ne_zero g)
  mul_comm _ _ := ext fun _ => mul_comm ..

/- Evaluation at an element as a homomorphism on character group. -/
def eval (g : G) : Char G →* qbar where
  toFun χ := χ g
  map_one' := one_apply g
  map_mul' χ ψ := χ.mul_apply ψ g

@[simp] lemma div_apply (ψ : Char G) (g : G) : (χ / ψ) g = χ g / ψ g := map_div (eval g) ..
@[simp] lemma pow_apply (n : ℕ) (g : G) : (χ ^ n) g = χ g ^ n := map_pow (eval g) ..
@[simp] lemma zpow_apply (n : ℤ) (g : G) : (χ ^ n) g = χ g ^ n := map_zpow (eval g) ..

lemma finiteIndex_ker [CompactSpace G] : χ.ker.FiniteIndex := by
  let := QuotientGroup.discreteTopology_iff.mpr χ.isOpen_ker
  have : Finite (G ⧸ χ.ker) := finite_of_compact_of_discrete
  exact ⟨Nat.card_pos.ne'⟩

omit [IsTopologicalGroup G] in
lemma isCyclic_quotient (h : χ.ker.FiniteIndex) : IsCyclic (G ⧸ χ.ker) := by
  apply isCyclic_of_injective_ringHom (QuotientGroup.lift χ.ker χ.toMonoidHom le_rfl)
  rw [injective_iff_map_eq_one]
  rintro x
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective _ x
  exact (QuotientGroup.eq_one_iff (N := χ.ker) g).mpr

lemma orderOf_eq (h : χ.ker.FiniteIndex) : orderOf χ = χ.ker.index := by
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one
    refine ext fun g => ?_
    rw [one_apply, pow_apply, ← map_pow]
    exact χ.ker.pow_index_mem g
  have := χ.isCyclic_quotient h
  obtain ⟨x,hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G ⧸ χ.ker)
  rw [Subgroup.index, ← hx]
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective _ x
  apply orderOf_dvd_of_pow_eq_one
  rw [← map_pow]
  apply (QuotientGroup.eq_one_iff _).mpr
  rw [χ.mem_ker, map_pow, ← pow_apply, pow_orderOf_eq_one, one_apply]

lemma orderOf_pos [CompactSpace G] : 0 < orderOf χ :=
  (χ.orderOf_eq χ.finiteIndex_ker).symm ▸ Nat.pos_of_ne_zero χ.finiteIndex_ker.index_ne_zero

omit [IsTopologicalGroup G] in

omit [IsTopologicalGroup G] in
/- Restriction to a subgroup. -/
def restrict (S : Subgroup G) : Char S :=
  χ.comp S.subtype continuous_subtype_val

end Char

namespace GalChar

variable {K L : IntermediateField ℚ ℂ}

/- Restriction to an overfield's Galois group. -/
def baseChange (χ : GalChar K) (h : K ≤ L) : GalChar L :=
  χ.comp (Subgroup.inclusion (GK_antitone h)) (continuous_subtype_val.subtype_mk _)

@[simp] lemma baseChange_apply (χ : GalChar K) (h : K ≤ L) (g : GK L) :
    χ.baseChange h g = χ (Subgroup.inclusion (GK_antitone h) g) := rfl

end GalChar

end OAI.NumberTheory.Transcendence.Arith.CFT

end
end

end

/- OAI/NumberTheory/Transcendence/Arith/CFT/Hecke.lean -/
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT

open Filter Topology NumberField
open scoped Classical

variable (K : Type*) [Field K] [NumberField K]

/- Finite order Hecke character, in the language of ideles. -/
structure Hecke extends Char (Idele K) where
  principal : ∀ x, toChar (Idele.diag x) = 1

namespace Hecke

variable {K} (ψ : Hecke K)

lemma injective_toChar : Function.Injective (toChar (K := K)) := by
  rintro ⟨_,_⟩ ⟨_,_⟩ rfl; rfl

instance : FunLike (Hecke K) (Idele K) qbar where
  coe ψ := ψ.toChar
  coe_injective _ _ h := injective_toChar (DFunLike.coe_injective h)

instance : MonoidHomClass (Hecke K) (Idele K) qbar where
  map_one ψ := map_one ψ.toChar
  map_mul ψ := map_mul ψ.toChar

@[simp] lemma coe_toChar : (ψ.toChar : Idele K → qbar) = ψ := rfl

lemma ext {ψ η : Hecke K} (h : ∀ x, ψ x = η x) : ψ = η := DFunLike.ext _ _ h

@[simp] lemma apply_diag (x : Kˣ) : ψ (Idele.diag x) = 1 := ψ.principal x

lemma mem_ker {x : Idele K} : x ∈ ψ.ker ↔ ψ x = 1 := Iff.rfl

lemma locallyConstant : IsLocallyConstant ψ := ψ.toChar.locallyConstant

lemma continuous : Continuous ψ := ψ.locallyConstant.continuous

instance : One (Hecke K) := ⟨⟨1, by simp⟩⟩
instance : Mul (Hecke K) := ⟨fun ψ η => ⟨ψ.toChar * η.toChar, by simp⟩⟩
instance : Inv (Hecke K) := ⟨fun ψ => ⟨ψ.toChar⁻¹, by simp⟩⟩
instance : Div (Hecke K) := ⟨fun ψ η => ⟨ψ.toChar / η.toChar, by simp⟩⟩
instance : Pow (Hecke K) ℕ := ⟨fun ψ n => ⟨ψ.toChar ^ n, by simp⟩⟩
instance : Pow (Hecke K) ℤ := ⟨fun ψ n => ⟨ψ.toChar ^ n, by simp⟩⟩
instance : CommGroup (Hecke K) :=
  injective_toChar.commGroup toChar rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

/- `toChar` as a multiplicative homomorphism. -/
def toCharHom : Hecke K →* Char (Idele K) where
  toFun := toChar
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] lemma orderOf_toChar : orderOf ψ.toChar = orderOf ψ :=
  orderOf_injective toCharHom injective_toChar _

@[simp] lemma one_apply (x : Idele K) : (1 : Hecke K) x = 1 := rfl
@[simp] lemma inv_apply (x : Idele K) : (ψ⁻¹) x = (ψ x)⁻¹ := rfl
@[simp] lemma pow_apply (n : ℕ) (x : Idele K) : (ψ ^ n) x = ψ x ^ n :=
  ψ.toChar.pow_apply n x

/- Evaluation at an idele. -/
def eval (x : Idele K) : Hecke K →* qbar := (Char.eval x).comp toCharHom

/- Local character. -/
def component (v : Place K) : Char v.Completionˣ :=
  ψ.toChar.comp (Idele.single v) (Idele.continuous_single v)

lemma component_apply (v : Place K) (x) : ψ.component v x = ψ (Idele.single v x) := rfl

/- Component map. -/
def componentHom (v : Place K) : Hecke K →* Char v.Completionˣ where
  toFun ψ := ψ.component v
  map_one' := Char.ext fun _ => rfl
  map_mul' _ _ := Char.ext fun _ => rfl

section
variable (η : Hecke K) (v : Place K)
@[simp] lemma component_one : (1 : Hecke K).component v = 1 := map_one (componentHom v)
@[simp] lemma component_mul :
    (ψ * η).component v = ψ.component v * η.component v := map_mul (componentHom v) ..
@[simp] lemma component_inv : (ψ⁻¹).component v = (ψ.component v)⁻¹ :=
  map_inv (componentHom v) ψ
@[simp] lemma component_div :
    (ψ / η).component v = ψ.component v / η.component v := map_div (componentHom v) ..
@[simp] lemma component_pow (n : ℕ) :
    (ψ ^ n).component v = ψ.component v ^ n := map_pow (componentHom v) ..
end

/- Value at minus one at an archimedean place. -/
def parity (v : InfinitePlace K) : qbar := ψ.component (.inf v) (-1)

lemma parity_eq_or (v : InfinitePlace K) :
    ψ.parity v = 1 ∨ ψ.parity v = -1 := by
  rw [parity, ← mul_self_eq_one_iff, ← map_mul]
  simp

open Place

/- Unramified at a finite place, i.e. trivial on local units. -/
def Unramified (v : FinPlace K) : Prop :=
  ∀ x ∈ (fin v).subgroup, ψ.component (fin v) x = 1

/- Value on uniformizer when unramified; zero otherwise. -/
def euler (v : FinPlace K) : qbar :=
  if ψ.Unramified v then ψ.component (fin v) v.uniformizer else 0

section
variable {ψ} {v : FinPlace K}

lemma unramified_iff :
    ψ.Unramified v ↔ ∀ x, v.ord x = 0 → ψ.component (fin v) x = 1 := by
  simp [Unramified, FinPlace.ord_eq_iff]

lemma Unramified.euler_eq (h : ψ.Unramified v) :
    ψ.euler v = ψ.component (fin v) v.uniformizer := ite_eq_left h

lemma Unramified.component_eq (h : ψ.Unramified v) (x) :
    ψ.component (fin v) x = ψ.euler v ^ v.ord x := by
  rw [h.euler_eq, ← map_zpow, ← div_eq_one_iff_eq ((ψ.component _).ne_zero _), ← map_div]
  apply unramified_iff.mp h
  change Multiplicative.toAdd (v.ordHom _) = 0
  rw [map_div, map_zpow, toAdd_div, toAdd_zpow]
  change v.ord x - _ • v.ord v.uniformizer = 0
  simp

@[simp] lemma unramified_one : (1 : Hecke K).Unramified v := by simp [Unramified]

@[simp] lemma euler_one : (1 : Hecke K).euler v = 1 := by simp [euler]

lemma Unramified.pow (h : ψ.Unramified v) (n : ℕ) : (ψ ^ n).Unramified v := by
  intro x hx; simp [h x hx]

lemma Unramified.euler_pow (h : ψ.Unramified v) (n : ℕ) :
    (ψ ^ n).euler v = ψ.euler v ^ n := by simp [euler, h, h.pow]

end

end Hecke
end OAI.NumberTheory.Transcendence.Arith.CFT

end
end

end

/- OAI/NumberTheory/Transcendence/Arith/CFT/Spec.lean -/
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT

open Filter NumberField Local Place

variable {K : IntermediateField ℚ ℂ} [NumberField K]

/- The graph of the character correspondence. -/
def Match (χ : GalChar K) (ψ : Hecke K) : Prop :=
  ∀ᶠ p : Nat.Primes in cofinite, ∀ (ι : qbar →+* Qpbar p) (g : GK K), IsGeoFrobK K ι g⁻¹ →
    ∀ x, (finPlace K ι).ord x = 1 → χ g = ψ.component (fin (finPlace K ι)) x

/- Local compatibilities at a finite place. See `Match.localInfo`. -/
structure LocalInfo (χ : GalChar K) (ψ : Hecke K) {p : ℕ} [Fact p.Prime]
    (ι : qbar →+* Qpbar p) : Prop where
  /- Value set on Frobenius lifts = value set on uniformizers. -/
  frobenius :
    χ '' {g | IsGeoFrobK K ι g⁻¹} =
    ψ.component (fin (finPlace K ι)) '' {x | (finPlace K ι).ord x = 1}
  /- Value set on inertia = value set on units. -/
  ramification :
    (fun g : localGal K ι => χ (resK K ι g)) '' {g | (g : GQp p) ∈ inertia p} =
    ψ.component (fin (finPlace K ι)) '' ((fin (finPlace K ι)).subgroup : Set _)
  /- Full local image. -/
  decomposition :
    Set.range (fun g : localGal K ι => χ (resK K ι g)) =
    Set.range (ψ.component (fin (finPlace K ι)))

/- Collection of reciprocity properties at a number field. -/
structure ReciprocityAt (K : IntermediateField ℚ ℂ) [NumberField K] : Prop where
  unique_left {χ χ' ψ} : Match (K := K) χ ψ → Match χ' ψ → χ = χ'
  unique_right {χ ψ ψ'} : Match (K := K) χ ψ → Match χ ψ' → ψ = ψ'
  exists_match (χ : GalChar K) : ∃ ψ, Match χ ψ
  fin_loc {χ ψ} : Match (K := K) χ ψ →
    ∀ {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p), LocalInfo χ ψ ι
  arch_loc {χ ψ} : Match (K := K) χ ψ → ∀ g (h : archConj g ∈ GK K),
    ψ.parity (.mk (archEmb K g)) = χ ⟨_, h⟩

class Reciprocity : Prop where
  atField (K : IntermediateField ℚ ℂ) [NumberField K] : ReciprocityAt K

class Existence : Prop where
  exists_match {K : IntermediateField ℚ ℂ} [NumberField K] (ψ : Hecke K) : ∃ χ, Match χ ψ

class Full : Prop extends Reciprocity, Existence

lemma Full.assemblyStep [Reciprocity] [Existence] : Full := {}

namespace Match

variable {χ χ' : GalChar K} {ψ ψ' : Hecke K}

lemma one : Match (K := K) 1 1 := by simp [Match]

lemma mul (h : Match χ ψ) (h' : Match χ' ψ') : Match (χ * χ') (ψ * ψ') := by
  filter_upwards [h, h'] with p h h' ι g hg x hx
  simp [h ι g hg x hx, h' ι g hg x hx]

lemma inv (h : Match χ ψ) : Match χ⁻¹ ψ⁻¹ := by
  filter_upwards [h] with p h ι g hg x hx
  simp [h ι g hg x hx]

lemma div (h : Match χ ψ) (h' : Match χ' ψ') : Match (χ / χ') (ψ / ψ') := by
  simpa only [div_eq_mul_inv] using h.mul h'.inv

lemma pow (h : Match χ ψ) (n : ℕ) : Match (χ ^ n) (ψ ^ n) := by
  filter_upwards [h] with p h ι g hg x hx
  simp [h ι g hg x hx]

variable [Reciprocity]

lemma unique_left (h : Match χ ψ) (h' : Match χ' ψ) : χ = χ' :=
  (Reciprocity.atField K).unique_left h h'

lemma unique_right (h : Match χ ψ) (h' : Match χ ψ') : ψ = ψ' :=
  (Reciprocity.atField K).unique_right h h'

lemma localInfo (h : Match χ ψ) {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p) :
    LocalInfo χ ψ ι := (Reciprocity.atField K).fin_loc h ι

variable {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)

lemma unramified_iff (h : Match χ ψ) :
    ψ.Unramified (finPlace K ι) ↔
    ∀ g : localGal K ι, (g : GQp p) ∈ inertia p → χ (resK K ι g) = 1 := by
  have h' := (h.localInfo ι).ramification
  exact (Set.image_subset_iff (t := {1})).symm.trans
    ((h' ▸ Set.image_subset_iff))

lemma euler (h : Match χ ψ) (hu : ψ.Unramified (finPlace K ι)) {g : GK K}
    (hg : IsGeoFrobK K ι g⁻¹) : ψ.euler (finPlace K ι) = χ g := by
  obtain ⟨x,hx,he⟩ := ((h.localInfo ι).frobenius).le ⟨g,hg,rfl⟩
  simpa [hu.component_eq, show (finPlace K ι).ord x = 1 from hx] using he

end Match

/- Corresponding Hecke character (chooses a match when available). -/
def GalChar.hecke (χ : GalChar K) : Hecke K :=
  open Classical in if h : ∃ ψ, Match χ ψ then h.choose else 1

lemma GalChar.match_hecke [Reciprocity] (χ : GalChar K) : Match χ χ.hecke := by
  have h := (Reciprocity.atField K).exists_match χ
  rw [GalChar.hecke, dite_eq_left h]; exact h.choose_spec

variable [Reciprocity] (χ : GalChar K) (ψ : Hecke K)

lemma match_iff : Match χ ψ ↔ χ.hecke = ψ :=
  ⟨fun h => χ.match_hecke.unique_right h, fun h => h ▸ χ.match_hecke⟩

lemma GalChar.injective_hecke : Function.Injective (hecke (K := K)) :=
  fun χ _ h => χ.match_hecke.unique_left ((match_iff _ _).mpr h.symm)

/- Pull back finite-order characters along the Artin symbol. -/
def heckeHom : GalChar K →* Hecke K where
  toFun := GalChar.hecke
  map_one' := (match_iff _ _).mp Match.one
  map_mul' χ χ' := (match_iff _ _).mp (χ.match_hecke.mul χ'.match_hecke)

variable [Existence]

end OAI.NumberTheory.Transcendence.Arith.CFT

namespace OAI.NumberTheory.Transcendence.Arith.CFT

open NumberField Place

/- Assembly input: cyclotomic Hecke characters. -/
class CycloAux : Prop where
  exists_cyclo (K : IntermediateField ℚ ℂ) [NumberField K] (m : ℕ) [NeZero m]
    (φ : (ZMod m)ˣ →* qbar) :
    ∃ ψ : Hecke K,
      (∀ v : FinPlace K, ¬ v.resPrime.val ∣ m → ∀ x, v.ord x = 1 →
        ∀ z : (ZMod m)ˣ, z.val = v.asIdeal.absNorm → ψ.component (fin v) x = φ z) ∧
      (∀ v : InfinitePlace K, v.IsReal → ψ.parity v = φ (-1))

end OAI.NumberTheory.Transcendence.Arith.CFT

end
end

end

/- OAI/NumberTheory/Transcendence/Arith/CFT/HeckeExt.lean -/
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT.Hecke

open Filter NumberField Place

variable {K : Type*} [Field K] [NumberField K] (ψ : Hecke K)

lemma le_ker_diag : Idele.diag.range ≤ ψ.ker := by
  rintro _ ⟨x, rfl⟩
  exact ψ.principal x

lemma eventually_unramified : ∀ᶠ v : FinPlace K in cofinite, ψ.Unramified v :=
  (Place.eventually_iff_fin.mp (Idele.eventually_single_le ψ.isOpen_ker)).mono
    (fun _ h _ hx => h hx)

lemma tail_le_ker_iff (S : Set (Place K)) (hs : ∀ v : InfinitePlace K, .inf v ∈ S) :
    Idele.tail S ≤ ψ.ker ↔ ∀ v : FinPlace K, .fin v ∉ S → ψ.Unramified v := by
  rw [Idele.tail_le_iff (ψ.ker.isClosed_of_isOpen ψ.isOpen_ker)]
  constructor
  · intro h v hv x hx
    exact h _ hv hx
  · rintro h (v|v) hv x hx
    · exact (hv (hs v)).elim
    · exact h v hv x hx

variable {ψ η : Hecke K}

lemma ext_uniformizer
    (h : ∀ᶠ v : FinPlace K in cofinite,
      ∃ x, v.ord x = 1 ∧ ψ.component (.fin v) x = η.component (.fin v) x) : ψ = η := by
  rw [← div_eq_one]
  suffices he : (ψ / η).ker = ⊤ from
    ext (fun _ => (ψ / η).mem_ker.mp <| he ▸ Subgroup.mem_top _)
  refine Idele.eq_top_of_uniformizers (ψ / η).isOpen_ker (ψ / η).le_ker_diag ?_
  filter_upwards [h] with v ⟨x,hx,h⟩
  refine ⟨x,hx, ?_⟩
  change (ψ/η).component _ x = 1
  simp [h]

end OAI.NumberTheory.Transcendence.Arith.CFT.Hecke

end
end

end

/- OAI/NumberTheory/Transcendence/Arith/CFT/HeckeFinite.lean -/
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT.Hecke

open Place NumberField

variable {K : Type*} [Field K] [NumberField K] (ψ : Hecke K)

lemma finiteIndex_ker : ψ.ker.FiniteIndex :=
  Idele.finiteIndex ψ.isOpen_ker ψ.le_ker_diag

lemma orderOf_eq : orderOf ψ = ψ.ker.index :=
  (orderOf_toChar ψ).symm.trans (ψ.toChar.orderOf_eq ψ.finiteIndex_ker)

lemma orderOf_pos : 0 < orderOf ψ := by
  rw [orderOf_eq]
  exact Nat.pos_of_ne_zero ψ.finiteIndex_ker.index_ne_zero

lemma apply_pow_orderOf (x : Idele K) : ψ x ^ orderOf ψ = 1 := by
  rw [← pow_apply, pow_orderOf_eq_one, one_apply]

lemma norm_map_apply {k : Type*} [NormedField k] (i : qbar →+* k) (x : Idele K) :
    ‖i (ψ x)‖ = 1 := by
  apply pow_left_inj₀ (norm_nonneg _) zero_le_one ψ.orderOf_pos.ne' |>.mp
  rw [← norm_pow, ← map_pow, apply_pow_orderOf, map_one, norm_one, one_pow]

lemma norm_apply (x : Idele K) : ‖ψ x‖ = 1 :=
  ψ.norm_map_apply (RingHom.id _) x

@[simp] lemma norm_coe_apply (x : Idele K) : ‖(ψ x : ℂ)‖ = 1 :=
  ψ.norm_apply x

lemma norm_component (v : Place K) (x) : ‖ψ.component v x‖ = 1 :=
  ψ.norm_apply _

@[simp] lemma norm_coe_component (v : Place K) (x) : ‖(ψ.component v x : ℂ)‖ = 1 :=
  ψ.norm_component v x

lemma norm_euler_le (v : FinPlace K) : ‖ψ.euler v‖ ≤ 1 := by
  by_cases h : ψ.Unramified v <;> simp [euler, h]

open Infinity

lemma component_inf (v : InfinitePlace K) (x) :
    ψ.component (.inf v) x = if sign v x = 1 then 1 else ψ.parity v := by
  have h := sign_ker_le v (ψ.component (.inf v)).isOpen_ker
  rcases Int.units_eq_one_or (sign v x) with h' | h'
  · rw [ite_eq_left h']; exact h h'
  have hr : v.IsReal := by
    by_contra hn
    have := sign_complex (InfinitePlace.not_isReal_iff_isComplex.mp hn) x
    simp [h'] at this
  rw [ite_eq_right (by simp [h']), parity,
    ← div_eq_one_iff_eq ((ψ.component (.inf v)).ne_zero _), ← map_div]
  apply h
  rw [MonoidHom.mem_ker, map_div, sign_neg_one hr, h', div_self']

end OAI.NumberTheory.Transcendence.Arith.CFT.Hecke

end
end

end

/- OAI/NumberTheory/Transcendence/Arith/CFT/SpecNorm.lean -/
section

/- Interface for the cyclic lower norm bound. -/

section
namespace OAI.NumberTheory.Transcendence.Arith.CFT

structure NormBoundAt (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] : Prop where
  isOpen : IsOpen ((Idele.normMap (algebraMap K L)).range : Set (Idele K))
  mem (x : Idele K) :
    x ∈ (Idele.normMap (algebraMap K L)).range ↔
    ∀ (v : Place K) (w : Place L) (h : w.comap (algebraMap K L) = v),
      x v ∈ (Place.normMap h).range
  index [IsCyclic Gal(L/K)] :
    let k := ((Idele.diag (K := K)).range ⊔
      (Idele.normMap (algebraMap K L)).range).index
    k ≠ 0 ∧ Module.finrank K L ∣ k
  localIndex (v : Place K) (w : Place L) (h : w.comap (algebraMap K L) = v)
      [IsCyclic (MulAction.stabilizer Gal(L/K) w)] :
    (Place.normMap h).range.index = w.relDeg (algebraMap K L)

def NormBound : Prop :=
  ∀ (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [IsGalois K L], NormBoundAt K L

end OAI.NumberTheory.Transcendence.Arith.CFT

end

end

/- OAI/NumberTheory/Transcendence/Arith/CFT/Field.lean -/
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT

namespace Char

variable {K L : IntermediateField ℚ ℂ} [NumberField K] (χ : Char (GK K))

/- The fixed field of the kernel of `χ`. -/
def H : IntermediateField ℚ ℂ :=
  (exists_GKrel_eq χ.ker χ.isOpen_ker).choose

instance : NumberField χ.H :=
  (exists_GKrel_eq χ.ker χ.isOpen_ker).choose_spec.left

lemma le_H : K ≤ χ.H :=
  (exists_GKrel_eq χ.ker χ.isOpen_ker).choose_spec.right.left

lemma GKrel_H : GKrel K χ.H = χ.ker :=
  (exists_GKrel_eq χ.ker χ.isOpen_ker).choose_spec.right.right

instance : Algebra K χ.H := incAlg χ.le_H

instance : (GKrel K χ.H).Normal := by
  rw [χ.GKrel_H]
  infer_instance

instance : IsGalois K χ.H := galoisRel χ.le_H

lemma finrank_H : Module.finrank K χ.H = orderOf χ := by
  rw [χ.orderOf_eq χ.finiteIndex_ker, ← χ.GKrel_H]
  exact (index_GKrel χ.le_H).symm

lemma H_le_iff (h : K ≤ L) : χ.H ≤ L ↔ GKrel K L ≤ χ.ker := by
  rw [← χ.GKrel_H, GKrel_le_iff h]

section

variable [Algebra.IsAlgebraic ℚ L] [(GKrel K L).Normal] (h : K ≤ L) (h' : χ.H ≤ L)

/- Character on the relative Galois group of a Galois extension containing `χ.H`. -/
def onRel : letI := incAlg h; Gal(L/K) →* qbar :=
  letI := incAlg h
  (QuotientGroup.lift (GKrel K L) χ.toMonoidHom ((χ.H_le_iff h).mp h')).comp
    (galRelEquiv h).symm.toMulEquiv.toMonoidHom

@[simp] lemma onRel_restrictRel (g : GK K) : χ.onRel h h' (restrictRel h g) = χ g := by
  let := incAlg h
  change QuotientGroup.lift _ _ ((χ.H_le_iff h).mp h') ((galRelEquiv h).symm _) = _
  rw [← galRelEquiv_mk h, ContinuousMulEquiv.symm_apply_apply]
  rfl

end

/- `χ` realized on the Galois group of `χ.H`. -/
def onH : Gal(χ.H/K) →* qbar :=
  χ.onRel χ.le_H le_rfl

@[simp] lemma onH_restrictRel (g : GK K) :
    χ.onH (restrictRel χ.le_H g) = χ g :=
  χ.onRel_restrictRel ..

lemma onH_injective : Function.Injective χ.onH := by
  refine (injective_iff_map_eq_one χ.onH).mpr fun s => ?_
  obtain ⟨g, rfl⟩ := restrictRel_surjective χ.le_H s
  rw [onH_restrictRel, ← MonoidHom.mem_ker, ker_restrictRel, GKrel_H]
  exact id

instance : IsCyclic Gal(χ.H/K) :=
  isCyclic_of_injective_ringHom χ.onH χ.onH_injective

lemma baseChange_H [NumberField L] (h : K ≤ L) :
    (GalChar.baseChange χ h).H = L ⊔ χ.H := by
  have hker : GKrel L (L ⊔ χ.H) = (GalChar.baseChange χ h).ker := by
    rw [GKrel_sup, GKrel_self, top_inf_eq]
    ext g
    change Subgroup.inclusion (GK_antitone h) g ∈ GKrel K χ.H ↔ _
    rw [GKrel_H]
    rfl
  exact le_antisymm (((GalChar.baseChange χ h).H_le_iff le_sup_left).mpr hker.le)
    ((GKrel_le_iff (GalChar.baseChange χ h).le_H).mp (by rw [hker, GKrel_H]))

end Char
end OAI.NumberTheory.Transcendence.Arith.CFT

end
end

end

/- OAI/NumberTheory/Transcendence/Arith/CFT/SpecUpper.lean -/
section

section

namespace OAI.NumberTheory.Transcendence.Arith.CFT

/- Upper bound on norm index, via estimates of L-series among other things. -/
def UpperNorm : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L], IsOpen ((Idele.normMap (algebraMap K L)).range : Set (Idele K)) →
      (Idele.diag.range ⊔ (Idele.normMap (algebraMap K L)).range).index ≤ Module.finrank K L

/- The norm-subgroup case of existence for cyclic extensions. -/
def WeakExistence : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (χ : GalChar K) (ψ : Hecke K),
    (Idele.normMap (algebraMap K χ.H)).range ≤ ψ.ker → ∃ χ' : GalChar K, Match χ' ψ

end OAI.NumberTheory.Transcendence.Arith.CFT

end

end

/- OAI/NumberTheory/Transcendence/Arith/CFT/Dual.lean -/
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT

open Filter Topology NumberField

section Algebraic

variable {A B : Type*} [CommGroup A] [Finite A] [Group B]

lemma exists_hom_of_surjective {G G' M : Type*} [Group G] [Group G'] [Group M]
    (f : G →* G') (hs : Function.Surjective f) (g : G →* M) (h : f.ker ≤ g.ker) :
    ∃ g' : G' →* M, ∀ x, g' (f x) = g x := by
  let g' := f.liftOfSurjective hs ⟨g,h⟩
  have he : g'.comp f = g := congrArg Subtype.val
    ((f.liftOfSurjective hs).symm_apply_apply ⟨g,h⟩)
  exact ⟨g', DFunLike.congr_fun he⟩

lemma extends_char (f : B →* A) (g : B →* qbar) (h : f.ker ≤ g.ker) :
    ∃ g' : A →* qbar, ∀ x, g' (f x) = g x := by
  obtain ⟨e,he⟩ := exists_hom_of_surjective f.rangeRestrict f.rangeRestrict_surjective
    g.toHomUnits (by
      rw [MonoidHom.ker_rangeRestrict]
      exact fun _ hx => MonoidHom.mem_ker.mpr (Units.ext (h hx)))
  obtain ⟨e',he'⟩ := MonoidHom.domRestrict_surjective qbar f.range e
  refine ⟨(Units.coeHom _).comp e', fun x => ?_⟩
  have : e' (f x) = g.toHomUnits x :=
    (DFunLike.congr_fun he' (f.rangeRestrict x)).trans (he x)
  exact congrArg Units.val this

lemma exists_char_eq (a : A) {z : qbar} (hz : z ^ orderOf a = 1) :
    ∃ χ : A →* qbar, χ a = z := by
  have hz0 : z ≠ 0 := by intro he; rw [he, zero_pow (orderOf_pos a).ne'] at hz; simp at hz
  let u := Units.mk0 z hz0
  have hu : u ^ orderOf a = 1 := Units.ext (by simpa [u] using hz)
  obtain ⟨χ,hχ⟩ := extends_char (zpowersHom _ a) ((Units.coeHom _).comp (zpowersHom _ u)) (by
    intro i hi
    obtain ⟨j,hj⟩ := orderOf_dvd_iff_zpow_eq_one.mpr (show a ^ i.toAdd = 1 from hi)
    have : u ^ i.toAdd = 1 := by rw [hj, zpow_mul, zpow_natCast, hu, one_zpow]
    exact congrArg Units.val this)
  exact ⟨χ, by simpa [u] using hχ (.ofAdd 1)⟩

end Algebraic

namespace Char

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/- Characters trivial on a subgroup. -/
def ann (U : Subgroup G) : Subgroup (Char G) where
  carrier := {χ | U ≤ χ.ker}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    rintro χ ψ (h : U ≤ χ.ker) (k : U ≤ ψ.ker) g hg
    rw [mem_ker, mul_apply, mem_ker _ |>.mp (h hg), mem_ker _ |>.mp (k hg), mul_one]
  inv_mem' := by
    rintro χ (h : U ≤ χ.ker) g hg
    rw [mem_ker, inv_apply, mem_ker _ |>.mp (h hg), inv_one]

lemma mem_ann {U : Subgroup G} {χ : Char G} : χ ∈ ann U ↔ U ≤ χ.ker := Iff.rfl

variable {U : Subgroup G} [U.Normal]

/- Characters lifted from a discrete quotient. -/
def dualIncl (h : IsOpen (U : Set G)) (ψ : G ⧸ U →* (↥qbar)ˣ) : ann U :=
  let φ := (Units.coeHom _).comp (ψ.comp (QuotientGroup.mk' U))
  have hle : U ≤ φ.ker := fun g hg => by
    change ((ψ g : (↥qbar)ˣ) : qbar) = 1
    rw [(QuotientGroup.eq_one_iff _).mpr hg, map_one, Units.val_one]
  ⟨⟨φ, Subgroup.isOpen_mono hle h⟩, hle⟩

/- Character correspondence for a discrete quotient. -/
def dualEquiv (h : IsOpen (U : Set G)) : (G ⧸ U →* (↥qbar)ˣ) ≃* ann U where
  toFun := dualIncl h
  map_mul' _ _ := Subtype.ext (Char.ext fun _ => rfl)
  invFun χ := QuotientGroup.lift U χ.val.toUnits
    (by rw [ker_toUnits]; exact χ.prop)
  left_inv ψ := MonoidHom.ext fun g => by
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective _ g
    exact Units.ext rfl
  right_inv _ := Subtype.ext (Char.ext fun _ => rfl)

variable [IsMulCommutative (G ⧸ U)] [U.FiniteIndex]

open scoped IsMulCommutative
lemma card_ann (h : IsOpen (U : Set G)) : Nat.card (ann U) = U.index := by
  rw [← Nat.card_congr (dualEquiv h).toEquiv]
  exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (G ⧸ U) qbar

end Char

namespace Char

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

end Char

namespace Char

variable {A : Type*} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
variable {U : Subgroup A} [U.FiniteIndex]

lemma card_ann' (h : IsOpen (U : Set A)) : Nat.card (ann U) = U.index := by
  have : IsMulCommutative (A ⧸ U) := IsMulCommutative.of_comm mul_comm
  exact card_ann h

end Char

namespace Hecke

variable {K : Type*} [Field K] [NumberField K]

/- Hecke characters trivial on a subgroup. -/
def ann (U : Subgroup (Idele K)) : Subgroup (Hecke K) :=
  (Char.ann U).comap toCharHom

lemma mem_ann {U : Subgroup (Idele K)} {ψ : Hecke K} :
    ψ ∈ ann U ↔ U ≤ ψ.ker := Iff.rfl

variable {U : Subgroup (Idele K)}

def annEquiv (hd : Idele.diag.range ≤ U) : ann U ≃* Char.ann U where
  toFun ψ := ⟨ψ.val.toChar, ψ.prop⟩
  invFun χ := ⟨⟨χ.val, fun x => (Char.mem_ann.mp χ.prop) (hd ⟨x,rfl⟩)⟩, χ.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

variable [U.FiniteIndex]

lemma card_ann (h : IsOpen (U : Set (Idele K))) (hd : Idele.diag.range ≤ U) :
    Nat.card (ann U) = U.index :=
  (Nat.card_congr (annEquiv hd).toEquiv).trans (Char.card_ann' h)

end Hecke

namespace Char

variable {A : Type*} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
variable [CompactSpace A] [TotallyDisconnectedSpace A]

end Char

section Simultaneous

variable {A G : Type*} [CommGroup A] [Group G]

variable [TopologicalSpace G] [IsTopologicalGroup G]

end Simultaneous

end OAI.NumberTheory.Transcendence.Arith.CFT

end
end

end

/- OAI/NumberTheory/Transcendence/Arith/CFT/FrobMatch.lean -/
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT

open Filter NumberField Local Place

variable {K : IntermediateField ℚ ℂ} [NumberField K]

/- Match at a specified prime in the unramified sense. -/
def FrobMatch (χ : GalChar K) (ψ : Hecke K) {p : ℕ} [Fact p.Prime]
    (ι : qbar →+* Qpbar p) : Prop :=
  ∀ g : GK K, IsGeoFrobK K ι g⁻¹ →
    ∀ x, (finPlace K ι).ord x = 1 → χ g = ψ.component (fin (finPlace K ι)) x

variable {χ : GalChar K} {ψ : Hecke K} {p : ℕ} [Fact p.Prime]
  {ι : qbar →+* Qpbar p}

lemma match_iff_frobMatch : Match χ ψ ↔
    ∀ᶠ p : Nat.Primes in cofinite, ∀ ι : qbar →+* Qpbar p, FrobMatch χ ψ ι := Iff.rfl

lemma exists_inverse_frob (K : IntermediateField ℚ ℂ) [NumberField K]
    (ι : qbar →+* Qpbar p) :
    ∃ g : GK K, IsGeoFrobK K ι g⁻¹ := by
  obtain ⟨g,h⟩ := exists_geoFrobK K ι
  exact ⟨g⁻¹, by rwa [inv_inv]⟩

namespace FrobMatch

variable (h : FrobMatch χ ψ ι)
include h

lemma unramified : ψ.Unramified (finPlace K ι) := by
  rw [Hecke.unramified_iff]
  intro x hx
  obtain ⟨g,hg⟩ := exists_inverse_frob K ι
  have ha := h g hg _ (finPlace K ι).ord_uniformizer
  have hb := h g hg ((finPlace K ι).uniformizer * x) (by rw [FinPlace.ord_mul]; simp [hx])
  rw [map_mul, ← ha] at hb
  exact (mul_eq_left₀ (χ.ne_zero _)).mp hb.symm

lemma at_frob {g : localGal K ι} (hg : IsGeoFrob (g : GQp p) (resCard K ι)) :
    χ (resK K ι g) = (ψ.euler (finPlace K ι))⁻¹ := by
  rw [← inv_inj, inv_inv, ← map_inv, h.unramified.euler_eq]
  apply h _ _ _ (finPlace K ι).ord_uniformizer
  rw [inv_inv, isGeoFrobK_iff]
  exact ⟨_,hg,rfl⟩

lemma inertia_trivial {g : localGal K ι} (hg : (g : GQp p) ∈ inertia p) :
    χ (resK K ι g) = 1 := by
  obtain ⟨f,hf,hf'⟩ := exists_geoFrobAt K ι
  let s : localGal K ι := ⟨f,hf⟩
  have hh := h.at_frob (g := s * g) (hf'.mul_inertia hg)
  rw [map_mul, map_mul, ← h.at_frob (g := s) hf'] at hh
  exact (mul_eq_left₀ (χ.ne_zero _)).mp hh

lemma at_frob_pow {n : ℕ} {g : localGal K ι}
    (hg : IsGeoFrob (g : GQp p) (resCard K ι ^ n)) :
    χ (resK K ι g) = (ψ.euler (finPlace K ι))⁻¹ ^ n := by
  obtain ⟨f,hf,hf'⟩ := exists_geoFrobAt K ι
  let s : localGal K ι := ⟨f,hf⟩
  have he := h.inertia_trivial (g := (s ^ n)⁻¹ * g)
    ((hf'.pow n).inv_mul_mem_inertia hg)
  calc
    _ = χ (resK K ι (s ^ n * ((s ^ n)⁻¹ * g))) := by simp
    _ = _ := by rw [map_mul, map_mul, he, mul_one, map_pow, map_pow, h.at_frob (g := s) hf']

lemma at_frob_pow' {n : ℕ} {g : localGal K ι}
    (hg : IsGeoFrob (g : GQp p) (resCard K ι ^ n))
    {x} (hx : (finPlace K ι).ord x = n) :
    χ (resK K ι g)⁻¹ = ψ.component (fin (finPlace K ι)) x := by
  rw [h.unramified.component_eq, hx, map_inv, h.at_frob_pow hg, inv_pow, inv_inv, zpow_natCast]

end FrobMatch

lemma eventually_finPlace {P : FinPlace K → Prop} :
    (∀ᶠ v in cofinite, P v) ↔
      ∀ᶠ p : Nat.Primes in cofinite, ∀ ι : qbar →+* Qpbar p, P (finPlace K ι) := by
  constructor
  · intro h
    apply ((eventually_cofinite.mp h).image FinPlace.resPrime).subset
    intro p hp
    obtain ⟨ι, hi⟩ := not_forall.mp hp
    exact ⟨_, hi, Subtype.ext (resPrime_finPlace K ι)⟩
  · intro h
    have : Tendsto (fun v : FinPlace K => v.resPrime) cofinite cofinite :=
      fun _ hs => Set.Finite.preimage' hs fun p _ =>
        (FinPlace.finite_resPrime K p.val).subset fun _ he => congrArg Subtype.val he
    filter_upwards [this.eventually h] with v hv
    obtain ⟨ι, hi⟩ := exists_finPlace K v
    exact hi ▸ hv ι

lemma Match.eq_right (h : Match χ ψ) {ψ' : Hecke K} (h' : Match χ ψ') : ψ = ψ' := by
  apply Hecke.ext_uniformizer
  rw [eventually_finPlace]
  filter_upwards [h, h'] with p h h' ι
  obtain ⟨g,hg⟩ := exists_inverse_frob K ι
  refine ⟨_, (finPlace K ι).ord_uniformizer, ?_⟩
  exact (h ι g hg _ (finPlace K ι).ord_uniformizer).symm.trans
    (h' ι g hg _ (finPlace K ι).ord_uniformizer)

end OAI.NumberTheory.Transcendence.Arith.CFT

end
end

end

/- OAI/NumberTheory/Transcendence/Arith/CFT/HeckeNorm.lean -/
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT.Hecke

open Filter NumberField Place

variable {K L M : Type*} [Field K] [Field L] [Field M]
  [NumberField K] [NumberField L] [NumberField M] (i : K →+* L)

section Norm
variable (ψ : Hecke K)

/- Base change by norm. -/
def baseChange : Hecke L where
  toChar := ψ.toChar.comp _ (Idele.continuous_normMap i)
  principal x := by
    let := i.toAlgebra
    change ψ (Idele.normMap (algebraMap K L) (Idele.diag x)) = 1
    rw [Idele.normMap_diag, apply_diag]

@[simp] lemma baseChange_apply (x) :
    ψ.baseChange i x = ψ (Idele.normMap i x) := rfl

def baseChangeHom : Hecke K →* Hecke L where
  toFun := baseChange i
  map_one' := ext fun _ => rfl
  map_mul' _ _ := ext fun _ => rfl

lemma baseChange_id : ψ.baseChange (RingHom.id K) = ψ := by refine Hecke.ext fun _ => ?_; simp

lemma baseChange_comp (j : L →+* M) :
    ψ.baseChange (j.comp i) = (ψ.baseChange i).baseChange j := by
  refine Hecke.ext fun _ => ?_; simp [Idele.normMap_comp]

lemma baseChange_eq_one :
    ψ.baseChange i = 1 ↔ (Idele.normMap i).range ≤ ψ.ker := by
  constructor
  · rintro h _ ⟨x,rfl⟩; exact DFunLike.congr_fun h x
  · intro h; exact ext fun x => h ⟨x,rfl⟩

variable {i}

lemma component_baseChange {v : Place K} {w : Place L} (h : w.comap i = v) (x) :
    (ψ.baseChange i).component w x = ψ.component v (normMap h x) := by
  rw [component_apply, component_apply, baseChange_apply, Idele.normMap_single h]

lemma parity_baseChange {v : InfinitePlace K} {w : InfinitePlace L}
    (h : (Place.inf w).comap i = .inf v) (hw : w.IsReal) :
    (ψ.baseChange i).parity w = ψ.parity v := by
  rw [parity, component_baseChange ψ h, component_inf, Infinity.sign_normMap, Infinity.sign_neg_one hw]
  simp

variable {ψ} {v : FinPlace K} {w : FinPlace L}

lemma Unramified.baseChange (h : ψ.Unramified v) (he : w.comap i = v) :
    (ψ.baseChange i).Unramified w := by
  subst v
  apply unramified_iff.mpr
  intro x hx
  rw [component_baseChange ψ (comap_fin i w)]
  exact unramified_iff.mp h _ (by rw [FinPlace.ord_normMap, hx, mul_zero])

lemma Unramified.euler_baseChange (h : ψ.Unramified v) (he : w.comap i = v) :
    (ψ.baseChange i).euler w = ψ.euler v ^ w.relF i := by
  rw [(h.baseChange he).euler_eq]
  subst v
  rw [component_baseChange ψ (comap_fin i w), h.component_eq, FinPlace.ord_normMap]
  simp

end Norm

section Restrict
variable (ψ : Hecke L)

variable {ψ} {v : FinPlace K}

end Restrict

end OAI.NumberTheory.Transcendence.Arith.CFT.Hecke

end
end

end

/- OAI/NumberTheory/Transcendence/Arith/CFT/BaseChange.lean -/
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT

open Filter NumberField Local Place

variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L] {χ : GalChar K}
  {ψ : Hecke K} {i : K →+* L} {σ : GQ}

lemma FrobMatch.pull {p : ℕ} [Fact p.Prime] (hi : GalLift σ i) (ι : qbar →+* Qpbar p)
    (h : FrobMatch χ ψ (ι.comp σ.toRingHom)) :
    FrobMatch (χ.comp hi.pull hi.pull.continuous) (ψ.baseChange i) ι := by
  intro g hg x hx
  obtain ⟨s,hs,he⟩ := (isGeoFrobK_iff ..).mp hg
  have hv := hi.comap_finPlace ι
  change χ (hi.pull g) = _
  rw [show g = (resK L ι s)⁻¹ by simp [he], map_inv, hi.pull_resK,
    Hecke.component_baseChange ψ ((comap_fin ..).trans (congrArg fin hv))]
  have hc : resCard L ι =
      resCard K (ι.comp σ.toRingHom) ^ (finPlace L ι).relF i := by
    rw [resCard_eq_absNorm, resCard_eq_absNorm]
    exact FinPlace.absNorm_relF hv
  rw [hc] at hs
  exact h.at_frob_pow' (g := Subgroup.inclusion (hi.localGal_le ι) s) (n := (finPlace L ι).relF i)
    -- explicit rewrite: avoid expensive kernel comparison of localGal groups
    (by rw [Subgroup.coe_inclusion]; exact hs)
    (by rw [FinPlace.ord_normMap, hx, mul_one])

lemma Match.pull (h : Match χ ψ) (hi : GalLift σ i) :
    Match (χ.comp hi.pull hi.pull.continuous) (ψ.baseChange i) := by
  rw [match_iff_frobMatch] at h ⊢
  filter_upwards [h] with p hp ι
  exact FrobMatch.pull hi ι (hp _)

lemma Match.baseChange (h : Match χ ψ) (hi : K ≤ L) :
    Match (χ.baseChange hi) (ψ.baseChange (inc hi)) := by
  convert h.pull (GalLift.one hi) using 1
  refine Char.ext fun g => ?_
  change χ (Subgroup.inclusion (GK_antitone hi) g) = χ ((GalLift.one hi).pull g)
  rw [GalLift.pull_one]

lemma GalChar.hecke_baseChange [Reciprocity] (χ : GalChar K) (hi : K ≤ L) :
    (χ.baseChange hi).hecke = χ.hecke.baseChange (inc hi) :=
  (match_iff ..).mp (χ.match_hecke.baseChange hi)

lemma Match.trivial_norm (h : Match χ ψ) (hi : K ≤ L) (hk : GKrel K L ≤ χ.ker) :
    (Idele.normMap (inc hi)).range ≤ ψ.ker := by
  have he : χ.baseChange hi = 1 :=
    Char.ext fun g => hk (show Subgroup.inclusion (GK_antitone hi) g ∈ GKrel K L from g.prop)
  exact (ψ.baseChange_eq_one _).mp ((h.baseChange hi).eq_right (he.symm ▸ Match.one))

end OAI.NumberTheory.Transcendence.Arith.CFT

end
end

end

/- OAI/NumberTheory/Transcendence/Arith/CFT/NormCharacter.lean -/
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT

open Filter NumberField Place Local

variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]

lemma inc_over (h : K ≤ L) {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p) :
    Place.comap (inc h) (fin (finPlace L ι)) = fin (finPlace K ι) :=
  FinPlace.over (comap_finPlace ι h)

lemma relF_of_frob (h : K ≤ L) {p : ℕ} [Fact p.Prime] {ι : qbar →+* Qpbar p}
    {g : GK K} (hg : IsGeoFrobK K ι g⁻¹) (hm : (g : GQ) ∈ GK L) :
    (finPlace L ι).relF (inc h) = 1 := by
  have he := hg.resDeg_eq h (inv_mem hm)
  have hv : FinPlace.comap (inc h) (finPlace L ι) = finPlace K ι := comap_finPlace ι h
  rw [resDeg_eq_f, resDeg_eq_f, FinPlace.f_eq hv] at he
  exact (mul_eq_left₀ (finPlace K ι).f_pos.ne').mp he

lemma Match.trivial_left (lo : NormBound) {χ : GalChar K} (h : Match χ 1) : χ = 1 := by
  have hb := lo K χ.H
  suffices he : Idele.diag.range ⊔ (Idele.normMap (algebraMap K χ.H)).range = ⊤ by
    have := hb.index.2
    rwa [he, Subgroup.index_top, Nat.dvd_one, χ.finrank_H, orderOf_eq_one_iff] at this
  apply Idele.eq_top_of_uniformizers (Subgroup.isOpen_mono le_sup_right hb.isOpen) le_sup_left
  rw [match_iff_frobMatch] at h
  rw [eventually_finPlace]
  filter_upwards [h] with p hp ι
  specialize hp ι
  obtain ⟨g,hg⟩ := exists_inverse_frob K ι
  have hm : g ∈ GKrel K χ.H := by
    rw [Char.GKrel_H, Char.mem_ker, hp g hg _ (finPlace K ι).ord_uniformizer]
    simp
  refine ⟨normMap (inc_over χ.le_H ι) (finPlace χ.H ι).uniformizer, ?_,
    Subgroup.mem_sup_right ?_⟩
  · rw [FinPlace.ord_normMap, relF_of_frob χ.le_H hg hm]; simp
  · exact ⟨_,Idele.normMap_single (inc_over χ.le_H ι) _⟩

lemma Match.eq_left {χ χ' : GalChar K} {ψ} (h : Match χ ψ) (h' : Match χ' ψ)
    (lo : NormBound) : χ = χ' :=
  div_eq_one.mp ((div_self' ψ ▸ h.div h').trivial_left lo)

lemma Match.order_eq {χ : GalChar K} {ψ} (h : Match χ ψ) (lo : NormBound) :
    orderOf χ = orderOf ψ := by
  apply Nat.dvd_antisymm <;> apply orderOf_dvd_of_pow_eq_one
  · exact (pow_orderOf_eq_one ψ ▸ h.pow (orderOf ψ)).trivial_left lo
  · exact (pow_orderOf_eq_one χ ▸ h.pow (orderOf χ)).eq_right Match.one

namespace Descent

/- Norm subgroup for a cyclic character. -/
def norms (χ : GalChar K) : Subgroup (Idele K) :=
  Idele.diag.range ⊔ (Idele.normMap (inc χ.le_H)).range

/- The Hecke characters trivial on norms for the cyclic extension cut out by χ. -/
def ann (χ : GalChar K) := Hecke.ann (norms χ)

variable {χ : GalChar K} {ψ η : Hecke K}

lemma mem_ann :
    ψ ∈ ann χ ↔ ψ.baseChange (inc χ.le_H) = 1 := by
  rw [ann, Hecke.mem_ann, norms, sup_le_iff, and_iff_right ψ.le_ker_diag,
    Hecke.baseChange_eq_one]

lemma matched_mem (h : Match χ ψ) : ψ ∈ ann χ :=
  mem_ann.mpr ((ψ.baseChange_eq_one _).mpr (h.trivial_norm _ χ.GKrel_H.le))

lemma ann_baseChange (h : ψ ∈ ann χ) (hL : K ≤ L) :
    ψ.baseChange (inc hL) ∈ ann (χ.baseChange hL) := by
  have hl : χ.H ≤ (χ.baseChange hL).H := by rw [Char.baseChange_H]; exact le_sup_right
  rw [mem_ann, ← Hecke.baseChange_comp,
    show (inc (χ.baseChange hL).le_H).comp (inc hL) = (inc hl).comp (inc χ.le_H) from rfl,
    Hecke.baseChange_comp, mem_ann.mp h]
  exact map_one (Hecke.baseChangeHom _)

/- Both norm bounds. -/
class Counts : Prop where
  lo : NormBound
  hi : UpperNorm

lemma Counts.assemblyStep (lo : NormBound) (hi : UpperNorm) : Counts := ⟨lo,hi⟩

variable [Counts]

lemma ann_card (χ : GalChar K) : Nat.card (ann χ) = orderOf χ := by
  have hb := Counts.lo K χ.H
  have hi : (norms χ).index ≤ _ := Counts.hi K χ.H hb.isOpen
  have : (norms χ).FiniteIndex := ⟨hb.index.1⟩
  have ho : IsOpen ((norms χ) : Set (Idele K)) := Subgroup.isOpen_mono le_sup_right hb.isOpen
  rw [ann, Hecke.card_ann ho le_sup_left, ← Char.finrank_H]
  exact hi.antisymm (Nat.le_of_dvd (Nat.pos_of_ne_zero hb.index.1) hb.index.2)

lemma finite_ann (χ : GalChar K) : Finite (ann χ) :=
  (Nat.card_pos_iff.mp ((ann_card χ).symm ▸ χ.orderOf_pos)).2

lemma exists_match_pow (hψ : ψ ∈ ann χ) (h : Match χ η) :
    ∃ k : ℕ, Match (χ ^ k) ψ := by
  have := finite_ann χ
  let e : ann χ := ⟨η,matched_mem h⟩
  have he : orderOf e = Nat.card (ann χ) := by
    rw [ann_card, ← orderOf_injective (ann χ).subtype (ann χ).subtype_injective]
    exact (h.order_eq Counts.lo).symm
  have hall : Subgroup.zpowers e = ⊤ := Subgroup.eq_top_of_card_eq _ (by rwa [Nat.card_zpowers])
  obtain ⟨n,hn⟩ := mem_powers_iff_mem_zpowers.mpr
    (hall.ge (Subgroup.mem_top ⟨ψ,hψ⟩))
  rw [← show η ^ n = ψ from congrArg Subtype.val hn]
  exact ⟨n,h.pow n⟩

end Descent
end OAI.NumberTheory.Transcendence.Arith.CFT

end
end

end

/- OAI/NumberTheory/Transcendence/Arith/CFT/CharPowers.lean -/
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT

open scoped Classical

namespace Char

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

lemma ker_le_pow (χ : Char G) (i : ℕ) : χ.ker ≤ (χ ^ i).ker := by
  intro x hx
  rw [mem_ker, pow_apply, χ.mem_ker.mp hx, one_pow]

lemma exists_pow_of_ker_le {χ ψ : Char G} (hf : χ.ker.FiniteIndex) (h : χ.ker ≤ ψ.ker) :
    ∃ i < orderOf χ, χ ^ i = ψ := by
  let H := G ⧸ χ.ker
  let a : H →* qbar := QuotientGroup.lift χ.ker χ.toMonoidHom le_rfl
  let b : H →* qbar := QuotientGroup.lift χ.ker ψ.toMonoidHom h
  have inj : Function.Injective a := by
    refine (injective_iff_map_eq_one a).mpr fun x => ?_
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective χ.ker x
    exact fun h => (QuotientGroup.eq_one_iff g).mpr h
  have := χ.isCyclic_quotient hf
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := H)
  have ho := orderOf_eq_card_of_forall_mem_zpowers hg
  have hroot := IsPrimitiveRoot.orderOf (a g)
  rw [orderOf_injective a inj, ho] at hroot
  obtain ⟨i, hi, he⟩ := hroot.eq_pow_of_pow_eq_one (ξ := b g)
    (by rw [← map_pow, pow_card_eq_one', map_one])
  rw [χ.orderOf_eq hf]
  refine ⟨i, hi, ext fun x => ?_⟩
  rw [pow_apply]
  change a (x : H) ^ i = b (x : H)
  obtain ⟨m, heq⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
  rw [← heq, map_zpow, map_zpow, ← he, ← zpow_natCast, ← zpow_natCast _ i, ← zpow_mul, ← zpow_mul, mul_comm]

variable [CompactSpace G]

lemma ker_le_iff_pow (χ ψ : Char G) : χ.ker ≤ ψ.ker ↔ ∃ i : ℕ, χ ^ i = ψ :=
  ⟨fun h =>
      let ⟨i, _, hi⟩ := exists_pow_of_ker_le χ.finiteIndex_ker h
      ⟨i, hi⟩,
    by rintro ⟨i, rfl⟩; exact χ.ker_le_pow i⟩

/- Enumerate all powers. -/
def powers (χ : Char G) : Finset (Char G) :=
  (Finset.range (orderOf χ)).image (χ ^ ·)

lemma mem_powers {χ ψ : Char G} : ψ ∈ χ.powers ↔ χ.ker ≤ ψ.ker := by
  simp only [powers, Finset.mem_image, Finset.mem_range]
  exact ⟨fun ⟨i, _, he⟩ => (ker_le_iff_pow ..).mpr ⟨i, he⟩,
    exists_pow_of_ker_le χ.finiteIndex_ker⟩

omit [CompactSpace G] in
lemma card_powers (χ : Char G) : χ.powers.card = orderOf χ := by
  rw [powers, Finset.card_image_of_injOn, Finset.card_range]
  simpa using pow_injOn_Iio_orderOf (x := χ)

end Char
end OAI.NumberTheory.Transcendence.Arith.CFT

end
end

end

/- OAI/NumberTheory/Transcendence/Arith/CFT/GalLocal.lean -/
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Arith.CFT.Char

open Classical
open scoped Local

variable {K : IntermediateField ℚ ℂ} [NumberField K] (χ : GalChar K) (v : FinPlace K)

/- Unramified at v. -/
def IsUnramified : Prop :=
  inertiaGroup v ≤ χ.ker

/- Value on arithmetic Frobenius if unramified, else zero. -/
def atPrime : qbar :=
  if χ.IsUnramified v then χ (arithFrob v) else 0

@[simp] theorem atPrime_ne_zero_iff : χ.atPrime v ≠ 0 ↔ χ.IsUnramified v := by
  simp [atPrime]

variable {χ v}

end Arith.CFT.Char

end OAI.NumberTheory.Transcendence

end
end

end

/- OAI/NumberTheory/Transcendence/Arith/CFT/FieldLocal.lean -/
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Local

variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
variable (h : K ≤ L) {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)

lemma Local.relIndex_localGal :
    (localGal L ι).relIndex (localGal K ι) = (finPlace L ι).place.relDeg (inc h) := by
  apply mul_right_cancel₀ (finPlace K ι).deg_pos.ne'
  have hind := Subgroup.relIndex_mul_index (localGal_antitone ι h)
  rw [index_localGal, index_localGal, finrank_localField, finrank_localField] at hind
  rw [hind, mul_comm]
  exact Place.deg_eq (FinPlace.over (comap_finPlace ι h))

lemma relIndex_GKrel_decompAt :
    (GKrel K L).relIndex (decompAt K ι) = (finPlace L ι).place.relDeg (inc h) := by
  rw [decompAt, ← Subgroup.index_comap]
  exact relIndex_localGal h ι

lemma decompAt_le_GKrel_iff :
    decompAt K ι ≤ GKrel K L ↔ (finPlace L ι).place.relDeg (inc h) = 1 := by
  rw [← Subgroup.relIndex_eq_one, relIndex_GKrel_decompAt h]

end OAI.NumberTheory.Transcendence.Arith

end
end

end

/- OAI/NumberTheory/Transcendence/Arith/Cyclo/Rat.lean -/
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Idele

open NumberField

namespace CycloRat

variable (v : FinPlace ℚ)

lemma ef : v.e = 1 ∧ v.f = 1 :=
  mul_eq_one.mp (show v.deg = 1 from v.place.rat_deg)

lemma absNorm : v.asIdeal.absNorm = v.resPrime.val := by
  rw [v.absNorm_eq, (ef v).2, pow_one]

def base : ℚˣ := Units.mk0 v.resPrime.val (Nat.cast_ne_zero.mpr v.resPrime.property.ne_zero)

lemma normDiag : ‖(diag (base v) v.place : v.place.Completion)‖ = v.step⁻¹ := by
  rw [diag_apply_val, Place.norm_algebraMap]
  simp [base, v.abv_resPrime, FinPlace.step, (ef v).1]

lemma normDiag_ne (w : FinPlace ℚ) (hw : w ≠ v) :
    ‖(diag (base v) w.place : w.place.Completion)‖ = 1 := by
  rw [diag_apply_val, base, Units.val_mk0]
  have hle : ‖algebraMap ℚ w.place.Completion ↑↑v.resPrime‖ ≤ 1 := by
    rw [map_natCast]; exact IsUltrametricDist.norm_natCast_le_one ..
  by_contra h
  have hlt := hle.lt_of_ne h
  have hm : (v.resPrime.val : 𝓞 ℚ) ∈ w.asIdeal := by
    rw [← w.abv_lt_one_iff]
    erw [w.place.norm_algebraMap _] at hlt
    simpa using hlt
  exact hw (FinPlace.rat_resPrime_injective
    (Subtype.ext ((w.prime_mem_iff _ v.resPrime.property).mp hm)))

lemma unitized (x : v.place.Completionˣ) :
    single v.place x / diag (base v ^ v.ord x) ∈ restricted ℚ ∅ := by
  rw [map_zpow]
  rw [mem_level]
  rintro (_ | w) _
  · simp
  rw [Place.mem_subgroup_fin, RestrictedProduct.div_apply, zpow_apply, Units.val_div_eq_div_val,
    norm_div, Units.val_zpow_eq_zpow_val, norm_zpow]
  by_cases e : w = v
  · subst w
    rw [single_same, normDiag, inv_zpow, ← zpow_neg, ← v.norm_eq]
    exact div_self (norm_ne_zero_iff.mpr x.ne_zero)
  · rw [single_ne (by simpa using e), normDiag_ne v w e]
    simp

end CycloRat

lemma clears_rat_empty : Clears ℚ ∅ := by
  refine eq_top_of_uniformizers ?_ le_sup_right (.of_forall fun v =>
    ⟨_, v.ord_uniformizer, ?_⟩)
  · apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
    exact Filter.mem_of_superset
      ((isOpen_level _).mem_nhds (show (1 : Idele ℚ) ∈ restricted ℚ ∅ from one_mem _))
      (SetLike.coe_subset_coe.mpr le_sup_left)
  · exact Subgroup.mem_sup.mpr ⟨_, CycloRat.unitized v v.uniformizer, _, ⟨_,rfl⟩,
      div_mul_cancel _ _⟩

lemma pm_of_diag_restricted_rat {a : ℚˣ} (ha : diag a ∈ restricted ℚ ∅) :
    a = 1 ∨ a = -1 := by
  let v : InfinitePlace ℚ := Classical.ofNonempty
  have h := Place.finprod_abv_pow_deg a.ne_zero
  simp_rw [Place.rat_deg, pow_one] at h
  rw [finprod_eq_single _ (.inf v)] at h
  · have e : (Place.inf v).abv (a : ℚ) = ‖(a : ℚ)‖ := by
      have he := v.map_ratCast (a : ℚ)
      rw [Rat.cast_id] at he
      exact he
    rw [e] at h
    change |((a : ℚ) : ℝ)| = 1 at h
    have h' : |(a : ℚ)| = 1 := by exact_mod_cast h
    exact (abs_eq (by norm_num) |>.mp h').imp Units.ext Units.ext
  · rintro (_ | w) hn
    · exact (hn (Place.rat_base_injective rfl)).elim
    have := mem_level.mp ha w.place (by simp [places])
    rw [Place.mem_subgroup_fin, diag_apply_val, Place.norm_algebraMap] at this
    exact this

end OAI.NumberTheory.Transcendence.Arith.Idele

end
end

end

/- OAI/NumberTheory/Transcendence/Arith/Cyclo/Character.lean -/
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Idele

open NumberField Place.Infinity

variable (p : ℕ) [Fact p.Prime]

namespace CycloRat

private def inf : InfinitePlace ℚ := Classical.ofNonempty

private def sgn : Idele ℚ →* ℚ_[p]ˣ :=
  (Units.map (Int.castRingHom _).toMonoidHom).comp ((sign inf).comp (eval (.inf inf)))

variable {p}

private def proj (v : PPlace ℚ p) : Idele ℚ →* ℚ_[p]ˣ :=
  (Units.map v.ratEquiv.toMonoidHom).comp (eval v.place)

private lemma proj_eq (v : PPlace ℚ p) (x : Idele ℚ) :
    (proj v x : ℚ_[p]) = v.ratEquiv (x v.place) := rfl

private lemma proj_diag (v : PPlace ℚ p) (a : ℚˣ) :
    (proj v (diag a) : ℚ_[p]) = ((a : ℚ) : ℚ_[p]) :=
  v.ratEquiv_algebraMap _

variable (p)

private lemma sgn_eq (x : Idele ℚ) :
    (sgn p x : ℚ_[p]) = ((sign inf (x (.inf inf)) : ℤ) : ℚ_[p]) := rfl

private def ratio : restricted ℚ ∅ →* ℚ_[p]ˣ :=
  (sgn p / proj Classical.ofNonempty).comp (restricted ℚ ∅).subtype

private lemma ratio_diag (a : ℚˣ) (ha : diag a ∈ restricted ℚ ∅) :
    ratio p ⟨diag a, ha⟩ = 1 := by
  change sgn p (diag a) / proj _ (diag a) = 1
  rw [div_eq_one]
  rcases pm_of_diag_restricted_rat ha with rfl | rfl
  · simp
  · apply Units.ext
    have hm : diag (-1) (.inf inf) = -1 := by ext; simp
    rw [sgn_eq, hm, sign_neg_one, proj_diag]
    · simp
    · exact ⟨inf.embedding, ComplexEmbedding.isReal_iff.mpr (Subsingleton.elim _ _), inf.mk_embedding⟩

private def rat : Idele ℚ →* ℚ_[p]ˣ :=
  extend clears_rat_empty.clearsPow (ratio p) (ratio_diag p)

private lemma rat_diag (a : ℚˣ) : rat p (diag a) = 1 := extend_diag ..

private lemma continuous_rat : Continuous (rat p) := by
  refine continuous_extend _ _ _ ?_
  have hs : Continuous (sgn p) := by
    unfold sgn
    exact (Units.continuous_map continuous_of_discreteTopology).comp
      ((continuous_sign _).comp (continuous_eval _))
  have hp (v : PPlace ℚ p) : Continuous (proj v) :=
    (Units.continuous_map (f := v.ratEquiv.toMonoidHom) v.isometry_ratEquiv.continuous).comp
      (continuous_eval _)
  exact (hs.div' (hp Classical.ofNonempty)).comp continuous_subtype_val

variable {p}

private lemma via (v : PPlace ℚ p) (x : Idele ℚ) (hx : x ∈ restricted ℚ ∅) :
    rat p x = sgn p x / proj v x := by
  rw [Subsingleton.elim v Classical.ofNonempty]
  exact (extend_apply clears_rat_empty.clearsPow (ratio p) (ratio_diag p) ⟨x,hx⟩).trans (pow_one _)

variable (p)

private lemma norm_rat (x : Idele ℚ) : ‖(rat p x : ℚ_[p])‖ = 1 := by
  obtain ⟨y, hy, a, rfl⟩ := clears_rat_empty.factor x
  let v : PPlace ℚ p := Classical.ofNonempty
  rw [map_mul, rat_diag, mul_one, via v y hy, Units.val_div_eq_div_val, norm_div,
    proj_eq, sgn_eq, v.norm_ratEquiv]
  have h : ‖(y v.place : v.place.Completion)‖ = 1 :=
    (Place.mem_subgroup_fin ..).mp (mem_level.mp hy v.place (by simp [PPlace.place]))
  rw [h, div_one]
  rcases Int.units_eq_one_or (sign inf (y (.inf inf))) with h | h <;> simp [h]

private lemma rat_inf (w : InfinitePlace ℚ) (x : (Place.inf w).Completionˣ) :
    (rat p (single _ x) : ℚ_[p]) = ((sign w x : ℤ) : ℚ_[p]) := by
  have he : w = inf := Place.inf.inj (Place.rat_base_injective rfl)
  subst w
  rw [via (v := Classical.ofNonempty), Units.val_div_eq_div_val, proj_eq, sgn_eq, single_same,
    single_ne (by intro h; cases h), Units.val_one, map_one, div_one]
  exact (single_mem_level _).mpr fun _ => by simp

private lemma sgn_base (v : FinPlace ℚ) : sgn p (diag (base v)) = 1 := by
  ext
  have h : sign inf (diag (base v) (.inf inf)) = 1 := by
    rw [Place.Infinity.sign_eq_one_iff]
    intro hv
    rw [diag_apply_val, base, Units.val_mk0, map_natCast, map_natCast]
    exact_mod_cast v.resPrime.property.pos
  simp [sgn_eq, h]

variable {p}

private lemma rat_fin (v : FinPlace ℚ) (x : v.place.Completionˣ) (w : PPlace ℚ p) :
    (rat p (single _ x) : ℚ_[p]) =
      (v.asIdeal.absNorm : ℚ_[p]) ^ v.ord x / proj w (single _ x) := by
  have hs : sgn p (single _ x) = 1 := by
    apply Units.ext
    rw [sgn_eq, single_ne (by simp), map_one]
    simp
  have h := via w _ (unitized v x)
  rw [map_div, rat_diag, div_one, map_div, hs, map_div, map_zpow, map_zpow, sgn_base, one_zpow,
    div_one, one_div, inv_div] at h
  rw [h, Units.val_div_eq_div_val, map_zpow, Units.val_zpow_eq_zpow_val, proj_diag,
    base, Units.val_mk0, Rat.cast_natCast, absNorm]

end CycloRat

open CycloRat

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

private def atRat : Idele K →* ℚ_[p]ˣ :=
  (rat p).comp (normMap (algebraMap ℚ K))

private def unitVal : Idele K →* ℤ_[p] where
  toFun x := ⟨atRat p x, (norm_rat p _).le⟩
  map_one' := Subtype.ext (congrArg Units.val (map_one (atRat p (K := K))))
  map_mul' x y := Subtype.ext (congrArg Units.val (map_mul (atRat p) x y))

/- Cyclotomic idèle character, arithmetic convention. -/
def cyclo : Idele K →* ℤ_[p]ˣ := (unitVal p).toHomUnits

private lemma cyclo_eq (x : Idele K) :
    ((cyclo p x : ℤ_[p]) : ℚ_[p]) =
      rat p (normMap (algebraMap ℚ K) x) := rfl

lemma continuous_cyclo : Continuous (cyclo p (K := K)) := by
  have hv : Continuous (unitVal p (K := K)) :=
    ((Units.continuous_val.comp (continuous_rat p)).comp (continuous_normMap _)).subtype_mk _
  exact Units.continuous_iff.mpr ⟨hv,hv.comp continuous_inv⟩

lemma cyclo_eq_one_of_norm (x : Idele K) (h : normMap (algebraMap ℚ K) x ∈ diag.range) :
    cyclo p x = 1 := by
  obtain ⟨a, ha⟩ := h
  apply Units.ext; apply Subtype.ext
  rw [cyclo_eq, ← ha, rat_diag]; rfl

@[simp] lemma cyclo_diag (x : Kˣ) : cyclo p (diag x) = 1 :=
  cyclo_eq_one_of_norm p _ (by rw [normMap_diag]; exact ⟨_, rfl⟩)

lemma cyclo_inf (v : InfinitePlace K) (x : (Place.inf v).Completionˣ) :
    (cyclo p (single _ x) : ℤ_[p]) = (sign v x : ℤ) := by
  apply Subtype.ext
  rw [cyclo_eq, normMap_single (Place.comap_inf _ _), rat_inf, sign_normMap,
    PadicInt.coe_intCast]

lemma cyclo_inf_neg_one {v : InfinitePlace K} (hv : v.IsReal) :
    cyclo p (single (.inf v) (-1)) = -1 := by
  apply Units.ext
  rw [cyclo_inf, sign_neg_one hv]
  simp

variable {p}

private lemma cyclo_fin_aux (u : PPlace ℚ p) {w : FinPlace ℚ} {v : FinPlace K}
    (h : v.place.comap (algebraMap ℚ K) = w.place) (x : v.place.Completionˣ) :
    ((cyclo p (single _ x) : ℤ_[p]) : ℚ_[p]) =
      (v.asIdeal.absNorm : ℚ_[p]) ^ v.ord x /
        u.ratEquiv (single _ (Place.normMap h x) u.place) := by
  have hw : v.comap (algebraMap ℚ K) = w := Place.fin.inj h
  rw [cyclo_eq, normMap_single h, rat_fin _ _ u, proj_eq, FinPlace.ord_normMap,
      FinPlace.absNorm_relF hw, Nat.cast_pow, zpow_mul, zpow_natCast]

lemma cyclo_away {v : FinPlace K} (hv : v.resPrime.val ≠ p) (x : v.place.Completionˣ) :
    ((cyclo p (single _ x) : ℤ_[p]) : ℚ_[p]) =
      (v.asIdeal.absNorm : ℚ_[p]) ^ v.ord x := by
  let u : PPlace ℚ p := Classical.ofNonempty
  have h : u.place ≠ (v.comap (algebraMap ℚ K)).place := by
    intro e
    have eu : u.val = _ := Place.fin.inj e
    exact hv (by simpa [eu] using u.property)
  rw [cyclo_fin_aux u (Place.comap_fin _ _), single_ne h, Units.val_one, map_one, div_one]

end OAI.NumberTheory.Transcendence.Arith.Idele

end
end

end

/- OAI/NumberTheory/Transcendence/Arith/Cyclo/Auxiliary.lean -/
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open NumberField

variable {K : Type*} [Field K] [NumberField K]

namespace Idele

def cycloHat : Idele K →* ZHat where
  toFun x p := cyclo p.val x
  map_one' := by funext; simp
  map_mul' x y := by funext; simp

@[simp] lemma cycloHat_apply (x : Idele K) (p : Nat.Primes) :
    cycloHat x p = cyclo p.val x := rfl

lemma continuous_cycloHat : Continuous (cycloHat (K := K)) :=
  continuous_pi fun p => Units.continuous_val.comp (continuous_cyclo p.val)

variable (m : ℕ) [NeZero m]

def cycloMod : Idele K →* (ZMod m)ˣ :=
  ((ZHat.mod m).toMonoidHom.comp cycloHat).toHomUnits

lemma continuous_cycloMod : Continuous (cycloMod m (K := K)) :=
  Units.continuous_iff.mpr ⟨(ZHat.continuous_mod m).comp continuous_cycloHat,
    ((ZHat.continuous_mod m).comp continuous_cycloHat).comp continuous_inv⟩

@[simp] lemma cycloMod_diag (x : Kˣ) : cycloMod m (diag x) = 1 := by
  apply Units.ext
  have : cycloHat (diag x) = 1 := by funext; simp
  change ZHat.mod m (cycloHat _) = _
  rw [this, map_one]
  rfl

lemma cycloMod_inf_neg_one {v : InfinitePlace K} (hv : v.IsReal) :
    cycloMod m (single (.inf v) (-1)) = -1 := by
  have : cycloHat (single (.inf v) (-1)) = -1 := by funext; simp [cyclo_inf_neg_one _ hv]
  apply Units.ext
  change ZHat.mod m (cycloHat _) = _
  rw [this, map_neg, map_one]
  rfl

lemma cycloMod_away {v : FinPlace K} (hv : ¬ v.resPrime.val ∣ m)
    {x : v.place.Completionˣ} (hx : v.ord x = 1) :
    (cycloMod m (single _ x) : ZMod m) = v.asIdeal.absNorm := by
  change ZHat.mod m (cycloHat _) = _
  rw [← map_natCast (ZHat.mod m), ZHat.mod_eq, ZHat.dvd_iff]
  intro p
  simp only [Pi.sub_apply, Pi.natCast_apply, cycloHat_apply]
  by_cases h : v.resPrime.val = p.val
  · apply IsUnit.dvd
    rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
    exact p.property.coprime_iff_not_dvd.mpr (h ▸ hv)
  · have e : (cyclo p.val (single _ x) : ℤ_[p.val]) = v.asIdeal.absNorm := by
      apply Subtype.ext
      rw [cyclo_away h, hx, zpow_one, PadicInt.coe_natCast]
    rw [e, sub_self]
    exact dvd_zero _

end Idele

namespace CFT

variable (K) in
/- Hecke character via cyclotomy mod `m`. -/
def cycloHecke {m : ℕ} [NeZero m] (φ : (ZMod m)ˣ →* qbar) : Hecke K where
  toMonoidHom := φ.comp (Idele.cycloMod m)
  isOpen_ker := (isOpen_discrete {x | φ x = 1}).preimage (Idele.continuous_cycloMod m)
  principal x := by change φ (Idele.cycloMod m _) = 1; simp

lemma cycloHecke_apply {m : ℕ} [NeZero m] (φ : (ZMod m)ˣ →* qbar) (x : Idele K) :
    cycloHecke K φ x = φ (Idele.cycloMod m x) := rfl

theorem CycloAux.assemblyStep : CycloAux where
  exists_cyclo K _ m _ φ := by
    refine ⟨cycloHecke K φ, ?_, ?_⟩
    · intro v hv x hx z hz
      have h : Idele.cycloMod m (Idele.single _ x) = z :=
        Units.ext ((Idele.cycloMod_away m hv hx).trans hz.symm)
      rw [Hecke.component_apply, cycloHecke_apply, h]
    · intro v hv
      rw [Hecke.parity, Hecke.component_apply, cycloHecke_apply, Idele.cycloMod_inf_neg_one m hv]

end CFT

end OAI.NumberTheory.Transcendence.Arith

end
end

end
