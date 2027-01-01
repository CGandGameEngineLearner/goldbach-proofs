import Conjectures.LanglandsBridges.V4AdmissibleWeilComposition.CyclicCover
import Conjectures.LanglandsBridges.V4AdmissibleWeilComposition.CyclicIndex
import Conjectures.LanglandsBridges.V4AdmissibleWeilComposition.Normal
import Conjectures.LanglandsBridges.V4AdmissibleWeilComposition.Diagonal
import Conjectures.LanglandsBridges.V4AdmissibleWeilComposition.JordanPower
import Conjectures.LanglandsBridges.V4FunEffectiveFrobeniusJordanDescent

namespace AC

theorem crCyclic {G k : Type} [Group G] [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ}
    (r : G →* (Matrix (Fin n) (Fin n) k)ˣ) (φ : G)
    (h : ((Subgroup.zpowers (r φ)).comap r).FiniteIndex)
    (hss : Module.End.IsSemisimple (r φ).val.toLin') : cr r := by
  let K := (Subgroup.zpowers (r φ)).comap r
  have : K.FiniteIndex := h
  apply (restrictExtend r K.normalCore).mpr
  let f := r.comp K.normalCore.subtype
  have hle : f.range ≤ Subgroup.zpowers (r φ) := by
    rintro _ ⟨g,rfl⟩
    exact K.normalCore_le g.property
  obtain ⟨j,hj⟩ := (Subgroup.le_zpowers_iff _ _).mp hle
  let u := r φ ^ j
  have hu : u ∈ f.range := by rw [hj]; exact Subgroup.mem_zpowers u
  obtain ⟨y,hy⟩ := hu
  have hs : Module.End.IsSemisimple u.val.toLin' := FDJordan.ssnat _ hss j
  change cr f
  intro Y hY
  have hi : Y ∈ Module.End.invtSubmodule u.val.toLin' := by
    rw [← hy]
    exact fun {x} hx => hY y x hx
  obtain ⟨Z,hZ,hc⟩ := Module.End.isSemisimple_iff.mp hs Y hi
  refine ⟨Z,?_,hc⟩
  intro g
  have hg : f g ∈ Subgroup.zpowers u := by
    rw [show Subgroup.zpowers u = f.range from hj.symm]
    exact ⟨g,rfl⟩
  obtain ⟨z,hz⟩ := Subgroup.mem_zpowers_iff.mp hg
  rw [← hz]
  exact cyclicStable u Z (fun x hx => hZ hx) z

set_option maxHeartbeats 400000 in
theorem crA : (by
  classical
  exact
    ∀ (p l n : ℕ) [Fact p.Prime] [Fact l.Prime]
      (F k : Type) [Field F] [Algebra (RatFunc (ZMod p)) F]
      [FunctionField (ZMod p) F] [NormedField k] [NormedAlgebra (Padic l) k]
      [Algebra.IsAlgebraic (Padic l) k] [IsAlgClosed k] (ι : k ≃+* ℂ),
    let B := AlgebraicClosure F
    let Γ := B ≃ₐ[F] B
    let P := {v : ValuationSubring F // IsDiscreteValuationRing v}
    let I := Fin n
    let M := Matrix I I k
    let c := fun x : B => ∃ d : ℕ, 0 < d ∧ x ^ (p ^ d) = x
    let geom := {g : Γ | ∀ x, c x → g x = x}
    let W := {g : Γ | ∃ d : ℕ, (∀ x, c x → g x = x ^ (p ^ d)) ∨
      (∀ x, c x → (g⁻¹) x = x ^ (p ^ d))}
    let D := Γ →* Equiv.Perm I
    let act := fun (d : D) (g : Γ) (x : M) =>
      Matrix.of fun i j => x (d g⁻¹ i) (d g⁻¹ j)
    let coord := fun (x : Mˣ) (i : Bool × I × I) =>
      if i.1 then x.val i.2.1 i.2.2 else x.inv i.2.1 i.2.2
    let closed := fun (H : Subgroup Mˣ) =>
      ∀ x : Mˣ, (∀ f : MvPolynomial (Bool × I × I) k,
        (∀ y ∈ H, MvPolynomial.eval (coord y) f = 0) →
          MvPolynomial.eval (coord x) f = 0) → x ∈ H
    let action := fun (H : Subgroup Mˣ) (d : D) =>
      IsOpen (d.ker : Set Γ) ∧ ∀ g : Γ, ∀ x ∈ H, ∃ y ∈ H, y.val = act d g x.val
    let ss := fun x : M => ∃ b : Mˣ, ∀ i j, i ≠ j → (b.val * x * b.inv) i j = 0
    let twistSS := fun (d : D) (g : Γ) (x : M) =>
      ∃ m : ℕ, 0 < m ∧ d (g^m) = 1 ∧
        ss (((List.range m).map fun i => act d (g^i) x).prod)
    let cocycle := fun (H : Subgroup Mˣ) (d : D) (r : Γ → H) =>
      ∀ g ∈ W, ∀ h ∈ W, (r (g*h)).val.val = (r g).val.val * act d g (r h).val.val
    ∀ (H : Subgroup Mˣ) (τ : D) (a : Γ → H) (N : Subgroup Γ) (r : N →* Mˣ),
      (∀ g ∈ N, g ∈ W) → (∀ g ∈ N, τ g = 1) → (∀ g : N, r g = (a g.val).val) →
      Set.Finite (a '' geom) → (∀ g ∈ W, twistSS τ g (a g).val.val) → AC.cr r) := by
  classical
  intro p l n _ _ F k _ _ _ _ _ _ _ ι B Γ P I M c geom W D act coord closed action ss twistSS
    cocycle H τ a N r hN hτ hr hf hss
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap (Padic l) k).injective
  obtain ⟨φ,hφ⟩ := cyclicCover p F N hN
  apply crCyclic r φ
  · apply cyclicIndex r φ _ (hf.image (fun x : H => x.val))
    intro g
    obtain ⟨y,hy,hy'⟩ := hφ g
    exact ⟨y,⟨a y.val,⟨y.val,hy,rfl⟩,(hr y).symm⟩,hy'⟩
  · obtain ⟨m,hm,hτm,hs⟩ := hss φ.val (hN _ φ.property)
    rw [hr]
    apply FDJordan.ssroot n m _ hm.ne'
    have he : perm k τ φ.val = 1 := by
      rw [perm,MonoidHom.comp_apply,hτ _ φ.property,map_one]
    have ep : ((List.range m).map fun i => act τ (φ.val^i) (a φ.val).val.val).prod =
        ((a φ.val).val ^ m).val := by
      exact (rangePower τ φ.val (a φ.val).val m hτm).trans (by rw [he,mul_one])
    rw [← ep]
    exact (diag_iff _).mp hs

end AC
