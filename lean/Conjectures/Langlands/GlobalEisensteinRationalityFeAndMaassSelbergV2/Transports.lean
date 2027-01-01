import Conjectures.Langlands.GlobalEisensteinRationalityFeAndMaassSelbergV2.Averages
import Mathlib.GroupTheory.GroupAction.Quotient

namespace GlobalSeries
open AdelicHN IsDedekindDomain Matrix
open scoped Matrix
noncomputable section
variable {R S F : Type} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
  [Field F] [Algebra R F] [IsFractionRing R F] [Algebra S F] [IsFractionRing S F]
  [Finite (HeightOneSpectrum S)] {n q : ℕ}
  {v : HeightOneSpectrum R → ℕ}

theorem transports [Infinite S] (hp : ProductFormula v (weight (S := S) q) F)
    (hd : 0 < delta (weight (S := S) q)) (hq : 1 < q)
    (hs : ∀ I : Ideal S, I ≠ ⊥ → ∃ m : ℕ, I.absNorm = q ^ m)
    (x y : H n (Adele R S F)) :
    {a | a ∈ rationals (AdelicHN.diag R S) n ∧ x⁻¹*a*y ∈ compactGroup (integers R S F) n}.Finite := by
  classical
  let φ : F →+* Adele R S F := AdelicHN.diag R S
  let O := integers R S F
  let Γ := rationals φ n
  let T := {a | a ∈ Γ ∧ x⁻¹*a*y ∈ compactGroup O n}
  obtain ⟨u,hu⟩ := uniformScale_exists (R := R) (S := S) (F := F)
  obtain ⟨c,B,hB⟩ := clear_family hu (fun z : (Fin n × Fin n) × (Fin n × Fin n) =>
    x.val z.1.1 z.1.2 * y.inv z.2.1 z.2.2)
  choose a ha using fun g : ↥T => (show ∃ a, GeneralLinearGroup.map φ a = g.val from g.property.1)
  have hb (g : ↥T) (i j : Fin n) : Box R S B (c.val * (a g).val i j) := by
    let k := x⁻¹ * g.val * y
    have hk : k ∈ compactGroup O n := g.property.2
    have h : φ ((a g).val i j) = (x.val * k.val * y.inv) i j := by
      change (GeneralLinearGroup.map φ (a g)).val i j = (x * k * y⁻¹).val i j
      rw [ha,show x * k * y⁻¹ = g.val by unfold k; group]
    apply box_of_clear hu
    change (u^B).val * φ _ ∈ O
    rw [map_mul,h,← mul_assoc,Matrix.mul_apply,Finset.mul_sum]
    apply O.sum_mem
    intro t _
    rw [Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum]
    apply O.sum_mem
    intro p _
    rw [show (u^B).val * φ c.val * (x.val i p * k.val p t * y.inv t j) =
      (u^B).val * φ c.val * (x.val i p * y.inv t j) * k.val p t by ring]
    exact O.mul_mem (hB ((i,p),(t,j))) (((mem_compact O _).mp hk).1 p t)
  have hb' (g : ↥T) (i j : Fin n) : Box R S B.toNat (c.val * (a g).val i j) := by
    have hh := hb g i j
    exact ⟨hh.1,fun p => (hh.2 p).trans (WithZero.exp_le_exp.mpr (Int.self_le_toNat B))⟩
  obtain ⟨enc,inj⟩ := box_encode hq hs hp hd B.toNat
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective (fun g : ↥T => fun i j => enc (c.val * (a g).val i j))
  intro g g' he
  have he' : a g = a g' := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    exact mul_left_cancel₀ c.ne_zero (inj _ _ (hb' g i j) (hb' g' i j) (congrFun (congrFun he i) j))
  exact Subtype.ext ((ha g).symm.trans (he' ▸ ha g'))

theorem finite_stabilizer [Infinite S] (hp : ProductFormula v (weight (S := S) q) F)
    (hd : 0 < delta (weight (S := S) q)) (hq : 1 < q)
    (hs : ∀ I : Ideal S, I ≠ ⊥ → ∃ m : ℕ, I.absNorm = q ^ m)
    {K : Subgroup (H n (Adele R S F))} (hk : K ≤ compactGroup (integers R S F) n)
    (x : H n (Adele R S F) ⧸ K) :
    Finite (MulAction.stabilizer (rationals (AdelicHN.diag (F := F) R S) n) x) := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
  let Γ := rationals (AdelicHN.diag (F := F) R S) n
  let A := MulAction.stabilizer Γ (QuotientGroup.mk (s := K) g)
  have mem (a : A) : g⁻¹ * a.val.val * g ∈ compactGroup (integers R S F) n := by
    have eq : QuotientGroup.mk (s := K) (a.val.val * g) = QuotientGroup.mk g :=
      MulAction.mem_stabilizer_iff.mp a.property
    rw [mul_assoc]
    exact hk (QuotientGroup.eq.mp eq.symm)
  let T := {a | a ∈ Γ ∧ g⁻¹*a*g ∈ compactGroup (integers R S F) n}
  have hT : Finite T := (transports hp hd hq hs g g).to_subtype
  apply Finite.of_injective (fun a : A => (⟨a.val.val,a.val.property,mem a⟩ : ↥T))
  exact fun _ _ he => Subtype.ext (Subtype.ext (congrArg (fun z : ↥T => z.val) he))

end
end GlobalSeries