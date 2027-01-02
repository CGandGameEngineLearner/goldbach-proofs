import Mathlib
import Conjectures.EdgePublic.HcCompactFactorizationWeightBound

open Filter Topology

namespace HCF
theorem extract (F : Type*) [NontriviallyNormedField F] [IsUltrametricDist F]
    (r n : ℕ) (χ : Fin n → Fin r → ℤ)
    (hspan : Submodule.span ℤ (Set.range χ) = ⊤) : (by
  classical
  exact
    ∀ (π : F), 0 < ‖π‖ → ‖π‖ < 1 →
    let M := Matrix (Fin n) (Fin n) F
    let co := fun (A : Mˣ) (w : Fin n → ℤ) (s : F) =>
      (A : M) * Matrix.diagonal (fun i => s ^ w i) * (↑A⁻¹ : M)
    let fil := fun (A : Mˣ) (w : Fin n → ℤ) (k : ℤ) =>
      Submodule.span F {x : Fin n → F | ∃ i, k ≤ w i ∧ x = fun j => (A : M) j i}
    ∀ (A : Mˣ) (w : Fin n → ℤ) (K R : Set Mˣ), IsCompact K → IsCompact R →
    ∀ (left right : ℕ → Mˣ) (lam : ℕ → Fin r → ℤ),
    (∀ k, 0 < k → left k ∈ K ∧ right k ∈ R ∧
      co A w (π ^ (-(k : ℤ))) = (left k : M) *
        Matrix.diagonal (fun i => π ^ (∑ j, χ i j * lam k j)) * (right k : M)) →
    (∃ C : ℝ, 0 ≤ C ∧ ∀ k, 0 < k → ∀ j,
      |(lam k j : ℝ) / (k : ℝ)| ≤ C) ∧
    ∀ τ : ℕ → ℕ, StrictMono τ →
    ∃ (d : Fin r → ℤ) (σ : ℕ → ℕ) (i : Mˣ) (e : Equiv.Perm (Fin n)),
    StrictMono σ ∧ Set.range σ ⊆ Set.range τ ∧ (∀ k, 0 < σ k) ∧ i ∈ K ∧
    Filter.Tendsto (fun k => left (σ k)) Filter.atTop (nhds i) ∧
    Filter.Tendsto (fun k => fun j => (lam (σ k) j : ℝ) / (σ k : ℝ))
      Filter.atTop (nhds (fun j => -(d j : ℝ))) ∧
    (∀ u, ∑ j, χ u j * d j = w (e u))) := by
  classical
  intro π hp hp1 M co fil A w K R hK hR left right lam eq
  have joint : ∀ k, 0 < k → left k ∈ K ∪ R ∧ right k ∈ K ∪ R ∧
      co A w (π ^ (-(k : ℤ))) = (left k : M) *
        Matrix.diagonal (fun i => π ^ (∑ j, χ i j * lam k j)) * (right k : M) := by
    intro k hk
    obtain ⟨hl,hr,he⟩ := eq k hk
    exact ⟨Or.inl hl,Or.inr hr,he⟩
  refine ⟨Conjectures.EdgePublic.HcCompactFactorizationWeightBound F r n χ hspan π hp hp1
    A w (K ∪ R) (hK.union hR) left right lam joint, ?_⟩
  intro τ ht
  let T : ℕ → ℕ := fun k => τ (k+1)
  have hT : StrictMono T := ht.comp (strictMono_nat_of_lt_succ fun k => Nat.lt_succ_self (k+1))
  have pt (j : ℕ) : 0 < T j := (Nat.succ_pos j).trans_le (ht.id_le (j+1))
  obtain ⟨d,ρ,i,e,hρ,_,hl,hd,he⟩ :=
    Apt.extract hp hp1 χ hspan A w (K ∪ R) (hK.union hR) left right lam joint T hT pt
  have hi : i ∈ K :=
    hK.isClosed.mem_of_tendsto hl (Eventually.of_forall fun k => (eq _ (pt (ρ k))).1)
  refine ⟨d,T ∘ ρ,i,e,hT.comp hρ,?_,fun k => pt (ρ k),hi,hl,hd,he⟩
  rintro _ ⟨k,rfl⟩
  exact ⟨ρ k+1,rfl⟩
end HCF
