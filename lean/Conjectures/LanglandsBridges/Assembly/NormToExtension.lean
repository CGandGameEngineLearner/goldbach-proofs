import Conjectures.LanglandsBridges.Assembly.ClosureKernel
import Conjectures.LanglandsBridges.V3LeviFiniteProjectionWeilExtension

namespace LiuCentralCorrection
open Conjectures.LanglandsBridges
variable {Γ J H T Δ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [CompactSpace Γ] [TotallyDisconnectedSpace Γ] [T2Space Γ]
  [Group J] [TopologicalSpace J] [IsTopologicalGroup J] [T2Space J]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
  [CommGroup T] [Group Δ] [Fintype Δ]

/-- Apply the actual norm correction first, then take the arithmetic closure
of that same parameter. The matrix and finite-index conditions are required
only for this closure, not for the full ambient reductive group. -/
theorem normToExtension (W : Subgroup Γ) (φ : W) (d : W →* Multiplicative ℤ)
    (ρ : W →* J) (q : J →* H) (p : H →* Δ) (c : T →* J) (α : Δ →* MulAut T)
    (hd : d φ = Multiplicative.ofAdd 1) (hf : (q.comp ρ '' (d.ker : Set W)).Finite)
    (hs : Function.Surjective (p.comp (q.comp ρ)))
    (roots : ∀ n : ℕ, 0 < n → ∀ x : T, ∃ y : T, y ^ n = x)
    (range : (q.comp c).range = p.ker)
    (action : ∀ j t, c ((α (p (q j))) t) = j * c t * j⁻¹)
    (F : Subgroup J) (modCentre : ∃ s : Set J, s.Finite ∧ ∀ x ∈ Subgroup.centralizer (Set.range ρ),
      ∃ y ∈ s, y⁻¹ * x ∈ F) (cross : Finite (F ⊓ q.ker : Subgroup J))
    (hw : Dense (W : Set Γ)) (hk : IsClosed (W.subtype '' (d.ker : Set W)))
    (hn : ∀ m : ℕ, 0 < m → ∃ U : Set Γ, IsOpen U ∧ 1 ∈ U ∧
      ∀ w : W, (w : Γ) ∈ U → (m : ℤ) ∣ (d w).toAdd)
    (hc : ContinuousOn ρ (d.ker : Set W)) (hq : Continuous q) :
    let Θ := q.comp ρ '' (d.ker : Set W)
    let bound := Θ.ncard * (Fintype.card Δ * Nat.factorial Θ.ncard * Fintype.card Δ)
    ∃ (b : T) (σ : W →* J), (∀ δ, (α δ) b = b) ∧ c b ∈ Subgroup.center J ∧
      (∀ w, σ w = (c b) ^ (-(d w).toAdd) * ρ w) ∧ (∀ w ∈ d.ker, σ w = ρ w) ∧
      p.comp (q.comp σ) = p.comp (q.comp ρ) ∧
      Subgroup.centralizer (Set.range σ) = Subgroup.centralizer (Set.range ρ) ∧
      (Set.range (q.comp σ)).Finite ∧ (Set.range (q.comp σ)).ncard ≤ bound ∧
      ∀ (k : Type) [NontriviallyNormedField k] [CharZero k] [IsAlgClosed k]
        (D : Subgroup J) (inside : ∀ w, σ w ∈ D) (C : Subgroup D) (n : ℕ)
        (A : D →* Matrix (Fin n) (Fin n) k) (K : Subfield k)
        (eqs : Set (MvPolynomial (Bool × Fin n × Fin n) k)),
      let s := σ.codRestrict D inside
      let pts := fun x : D => fun t : Bool × Fin n × Fin n =>
        if t.1 then A x t.2.1 t.2.2 else A (x⁻¹) t.2.1 t.2.2
      (∀ x y : k, ‖x + y‖ ≤ max ‖x‖ ‖y‖) → IsClosed (K : Set k) →
      (∀ t : ℝ, IsCompact {x : k | x ∈ K ∧ ‖x‖ ≤ t}) →
      Topology.IsClosedEmbedding pts → (∀ w a, pts (s w) a ∈ K) →
      (∀ P : MvPolynomial (Bool × Fin n × Fin n) k,
        (∀ w, MvPolynomial.eval (pts (s w)) P = 0) → ∀ j, MvPolynomial.eval (pts j) P = 0) →
      (∀ j : D, q j.val = 1 ↔ ∀ P ∈ eqs, MvPolynomial.eval (pts j) P = 0) →
      C.Normal → C.FiniteIndex → (∀ x : C, ∃ z : Subgroup.center C, x * (z : C)⁻¹ ∈ commutator C) →
      (∀ w x, (A (s w)).charpoly.eval x = 0 → ‖x‖ = 1) ∧
      ∃! τ : Γ →* J, Continuous τ ∧ (∀ w : W, τ (w : Γ) = σ w) ∧
        Set.range (q.comp τ) = Set.range (q.comp σ) ∧
        Subgroup.centralizer (Set.range τ) = Subgroup.centralizer (Set.range ρ) := by
  classical
  intro Θ bound
  obtain ⟨_,u,fix,cent,_,σ,formula,ker,proj,same,_,fin,card⟩ :=
    V3LeviNormDegreeMultiple W J H T Δ d φ ρ q p c α hd hf hs roots range action
  refine ⟨_,σ,fix,cent,formula,ker,proj,same,fin,card,?_⟩
  intro k _ _ _ D inside C n A K eqs s pts hna hK hball hemb hpts dense equations normal index derive
  have cont : ContinuousOn σ (d.ker : Set W) := hc.congr ker
  have cs : ContinuousOn s (d.ker : Set W) :=
    (Topology.IsInducing.subtypeVal.continuousOn_iff).mpr cont
  have zfin := closureKernelFinite ρ q F modCentre cross s D.subtype Subtype.val_injective same
  obtain ⟨_,_,_,pure,τ,⟨ct,ext,_,image,central⟩,_⟩ := V3LeviFiniteProjectionWeilExtension k Γ D H W φ d s
    (q.comp D.subtype) C n A K eqs hw hd hk hn cs hna hK hball hemb hpts dense
    (hq.comp continuous_subtype_val) equations fin zfin normal index derive
  have cτ : Continuous (D.subtype.comp τ) := continuous_subtype_val.comp ct
  have e (w : W) : (D.subtype.comp τ) w.val = σ w := congrArg Subtype.val (ext w)
  refine ⟨pure,D.subtype.comp τ,⟨cτ,e,image,(central J D.subtype continuous_subtype_val).trans same⟩,?_⟩
  rintro ψ ⟨cp,agree,_,_⟩
  apply MonoidHom.ext
  exact fun g => congrFun (Continuous.ext_on hw cp cτ
    (fun y hy => (agree ⟨y,hy⟩).trans (e ⟨y,hy⟩).symm)) g

#print axioms normToExtension
end LiuCentralCorrection
