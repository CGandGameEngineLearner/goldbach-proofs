import New.Congruences.FirstOrder.RitterWeissFundamentalCocycles
import New.Congruences.FirstOrder.RitterWeissSylowNorm
import Lib.ClassField.Global.GlobalClassFormation

/-! # Restricted global fundamental class and the Sylow norm in the Tate term

The fixed field of each subgroup supplies its Hilbert 90, and restriction
of the global fundamental class generates its second cohomology with the
prescribed order. These statements use the idèle classes of the same field.
-/

noncomputable section

namespace New.OddPart.RitterWeiss.Tate

open NumberField
open scoped DiscreteCoefficients NumberField.AdeleRing Classical

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [IsGalois F K]
local notation "G" => K ≃ₐ[F] K
local notation "C" => Additive (IdeleClassGroup (𝓞 K) K)
local notation "α" => New.globalFundamentalClass F K
local notation "z" => formationGlobalCocycle α
local notation "ρ" => galoisClassRep F K

section Restriction

variable (H : Subgroup (K ≃ₐ[F] K))
local notation "L" => IntermediateField.fixedField H
private local instance : NumberField L :=
  have : FiniteDimensional ℚ L := Module.Finite.trans F L
  ⟨⟩
private abbrev fixedEquiv : (K ≃ₐ[L] K) ≃* H :=
  (L).fixingSubgroupEquiv.symm.trans (MulEquiv.subgroupCongr (IntermediateField.fixingSubgroup_fixedField H))
local notation "e" => fixedEquiv H
local notation "V" => New.ideleClassModule L K

private abbrev fixedAct (s : K ≃ₐ[L] K) (x : C) : C := (V).ρ s x

private theorem fixed_action (s : K ≃ₐ[L] K) (x : C) : fixedAct H s x = ρ ((e) s).val x :=
  classFormation_action (F := F) (K := K) (s.restrictScalars F) x

private def fixedCocycle : New.Z2 (V).ρ :=
  ⟨fun t ↦ (z).val (((e) t.1).val, ((e) t.2).val), continuous_of_discreteTopology,
    fun g h k ↦ by
      change (z).val (((e) (g*h)).val,((e) k).val) = (z).val (((e) g).val,((e) (h*k)).val) -
        (z).val (((e) g).val,((e) h).val) + fixedAct H g ((z).val (((e) h).val,((e) k).val))
      rw [map_mul, map_mul]
      exact ((z).property.2 ((e) g).val ((e) h).val ((e) k).val).trans
        (congrArg (_ + ·) (fixed_action H g _).symm)⟩

private theorem fixedCocycle_class :
    (Submodule.Quotient.mk (fixedCocycle H) : (V).H2) = New.globalFundamentalClass L K := by
  rw [← New.res_globalFundamentalClass_tower F L («L» := K)]
  let a := (α).out
  have h : (Submodule.Quotient.mk a : (New.ideleClassModule F K).H2) = α := Quotient.out_eq _
  exact congrArg (New.ideleClassResH2 F L K) h

/-- The ordinary degree-one premise on every restriction of the actual idèle-class action. -/
theorem globalFormation_h1 (a : H → C) (ha : ∀ g h : H, a (g*h) = a g + ρ g.val (a h)) :
    ∃ m : C, ∀ g : H, a g = ρ g.val m - m := by
  let u : New.Z1 (V).ρ := ⟨fun g ↦ a ((e) g), continuous_of_discreteTopology, fun g h ↦ by
    change a ((e) (g*h)) = a ((e) g) + fixedAct H g (a ((e) h))
    rw [map_mul, ha, fixed_action]⟩
  obtain ⟨m,hm⟩ := New.isTrivialH1_ideleClassModule L u
  refine ⟨m, fun g ↦ ?_⟩
  have h := hm ((e).symm g)
  change a ((e) ((e).symm g)) = fixedAct H ((e).symm g) m - (show C from m) at h
  rw [fixed_action H ((e).symm g) (show C from m)] at h
  simpa only [MulEquiv.apply_symm_apply] using h

/-- A multiple which is a coboundary on H is divisible by the order of H. -/
theorem globalFormation_order (n : ℤ) (a : H → C)
    (ha : ∀ g h : H, n • (z).val (g.val,h.val) = ρ g.val (a h) - a (g*h) + a g) :
    (Nat.card H : ℤ) ∣ n := by
  have hzero : (Submodule.Quotient.mk (n • fixedCocycle H) : (V).H2) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr
      ⟨fun g ↦ a ((e) g),continuous_of_discreteTopology,fun g h ↦ by
        change n • (z).val (((e) g).val,((e) h).val) = fixedAct H g (a ((e) h)) - a ((e) (g*h)) + a ((e) g)
        rw [fixed_action, map_mul]
        exact ha _ _⟩
  have ht : n • New.globalFundamentalClass L K = 0 := by
    rw [← fixedCocycle_class H]
    exact hzero
  have hd := (New.zsmul_globalFundamentalClass_eq_zero_iff L K n).mp ht
  rwa [← IsGalois.card_aut_eq_finrank L K, Nat.card_congr (e).toEquiv] at hd

/-- Every two-cocycle on H differs from an integral multiple of the
actual restricted representative by an explicit coboundary. -/
theorem globalFormation_generation (u : H × H → C)
    (hu : ∀ g h k : H, ρ g.val (u (h,k)) - u (g*h,k) + u (g,h*k) - u (g,h) = 0) :
    ∃ (n : ℤ) (a : H → C), ∀ g h : H,
      u (g,h) = n • (z).val (g.val,h.val) + (ρ g.val (a h) - a (g*h) + a g) := by
  let t : New.Z2 (V).ρ := ⟨fun s ↦ u ((e) s.1,(e) s.2),continuous_of_discreteTopology,fun g h k ↦ by
    change u ((e) (g*h),(e) k) = u ((e) g,(e) (h*k)) - u ((e) g,(e) h) + fixedAct H g (u ((e) h,(e) k))
    rw [map_mul,map_mul,fixed_action]
    have hzero := hu ((e) g) ((e) h) ((e) k)
    rw [← sub_eq_zero, ← neg_eq_zero]
    convert hzero using 1
    abel⟩
  obtain ⟨n,hn⟩ := New.exists_zsmul_globalFundamentalClass_eq L K (Submodule.Quotient.mk t)
  rw [← fixedCocycle_class H] at hn
  have hn' : (Submodule.Quotient.mk t : (V).H2) = Submodule.Quotient.mk (n • fixedCocycle H) := hn.symm
  obtain ⟨c,_,hc⟩ := (Submodule.Quotient.eq _).mp hn'
  let a : (K ≃ₐ[L] K) → C := c
  refine ⟨n,fun g ↦ a ((e).symm g),fun g h ↦ ?_⟩
  have he := hc ((e).symm g) ((e).symm h)
  change u ((e) ((e).symm g),(e) ((e).symm h)) - n • (z).val (((e) ((e).symm g)).val,((e) ((e).symm h)).val) =
    fixedAct H ((e).symm g) (a ((e).symm h)) - a ((e).symm g * (e).symm h) + a ((e).symm g) at he
  rw [fixed_action] at he
  simp only [MulEquiv.apply_symm_apply] at he
  change u (g,h) = n • (z).val (g.val,h.val) +
    (ρ g.val (a ((e).symm h)) - a ((e).symm (g*h)) + a ((e).symm g))
  rw [map_mul]
  exact sub_eq_iff_eq_add'.mp he

end Restriction

/-- The global Tate extension on the canonical fundamental class has trivial
Tate degree zero on every p-subgroup of the physical Galois group. -/
theorem globalFormation_norm {p : ℕ} [Fact p.Prime] (P : Subgroup G) [Fintype P] (hp : IsPGroup p P) :
    @H0TateVanishes P (action (z)).asModule _ _ _ (restrictSubgroupModule P (action (z)).asModule) :=
  h0TateVanishes_of_fundamental_restrictions (z) P hp
    (fun H _ ↦ globalFormation_h1 H) (fun H _ ↦ globalFormation_order H) (fun H _ ↦ globalFormation_generation H)

/-- Both vanishings used by the upper-kernel argument, on the same
global Tate term of the arithmetic square. -/
theorem globalFormation_vanishings {p : ℕ} [Fact p.Prime] (P : Subgroup G) [Fintype P] (hp : IsPGroup p P) :
    letI := restrictSubgroupModule P (action (z)).asModule
    New.Selmer.H1Vanishes ℤ P (action (z)).asModule ∧ H0TateVanishes P (action (z)).asModule :=
  ⟨h1Vanishes_tateAction (z) P (globalFormation_h1 P) (globalFormation_order P),
    globalFormation_norm P hp⟩

end New.OddPart.RitterWeiss.Tate
