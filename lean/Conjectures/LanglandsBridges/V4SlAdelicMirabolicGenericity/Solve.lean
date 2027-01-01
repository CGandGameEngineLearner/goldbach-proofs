import Conjectures.LanglandsBridges.V4SlAdelicMirabolicGenericity.Val
import Conjectures.LanglandsBridges.V4SlAdelicMirabolicGenericity.Test
import Conjectures.LanglandsBridges.V4SlAdelicMirabolicGenericity.Move

namespace MG

variable {p : ℕ} [Fact p.Prime] {F A V : Type} [Field F] [CharP F p]
    [CommRing A] [Nontrivial A] [Algebra F A] [TopologicalSpace A] [T2Space A]
    [IsTopologicalRing A] [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (ψ : A → ℂˣ) (π : Representation ℂ (G A n) V) (e : V →ₗ[ℂ] ℂ)
    (hc : ∃ C : Set A, IsCompact C ∧ ∀ x : A, ∃ a : F, x - algebraMap F A a ∈ C)
    (ht : IsLocallyConstant ψ) (ha : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (hj : ∀ x : A, (∀ a : F, ψ (algebraMap F A a * x) = 1) ↔ x ∈ Set.range (algebraMap F A))
    (hs : ∀ v : V, ∃ B : Set (Mat A n), IsOpen B ∧ 1 ∈ B ∧
      ∀ u : G A n, N u → u.val ∈ B → π u v = v)
    (he : ∀ g, Rat F g → ∀ v, e (π g v) = e v)
    (hcusp : ∀ r : ℕ, 0 < r → r < n → ∃ μ, avg (R r) μ ∧ ∀ v, μ (fun u => e (π u v)) = 0)

include p hc ht ha hj hs he in
theorem uniP (r k : ℕ) {μ ρ : (G A n → ℂ) →ₗ[ℂ] ℂ} (hμ : avg (T r) μ)
    (hρ : avg (T r) ρ) (v : V) : P ψ π e k μ v = P ψ π e k ρ v := by
  haveI : CharP A p := charP_of_injective_algebraMap (algebraMap F A).injective p
  exact unique (p:=p) hc (test ψ π e ht ha hj hs he k v) hμ hρ

include p hc ht ha hj hs he hcusp in
theorem descend (j : Fin n) (hpos : 0 < j.val)
    {μ : (G A n → ℂ) →ₗ[ℂ] ℂ} (hμ : avg (T j.val) μ) (hne : P ψ π e (j.val+1) μ ≠ 0) :
    ∃ ρ, avg (T (j.val-1)) ρ ∧ P ψ π e j.val ρ ≠ 0 := by
  haveI : CharP A p := charP_of_injective_algebraMap (algebraMap F A).injective p
  obtain ⟨ν,hν1,hν2⟩ := mean p A j.val
  have hν : plus ν := ⟨hν1,hν2⟩
  let Q := P ψ π e (j.val+1) μ
  let σ := pair ν μ (fun y x => y * col j x)
  have hσ : avg (T (j.val-1)) σ := addAvg j hpos hμ hν
  have hu := uniP (p:=p) ψ π e hc ht ha hj hs he
  have hi := covP ψ π e he hμ (fun ρ hρ => hu j.val (j.val+1) hμ hρ)
  refine ⟨σ,hσ,?_⟩
  intro hzero
  apply hne
  ext v
  let f := fun x => Q (π (col j x) v)
  have per (x : Fin j.val → A) (b : Fin j.val → F) :
      f (x + fun i => algebraMap F A (b i)) = f x := by
    unfold f Q
    rw [add_comm x,colAdd,map_mul,Module.End.mul_apply]
    exact hi _ (colRat F j b) (colRows j _) (colRows j _) _
  have z : ν f = 0 := by
    obtain ⟨ρ,hρ,hρ'⟩ := hcusp j.val hpos j.isLt
    have h := hu _ (j.val+1) hσ (vanishAvg j.val hσ hρ) v
    rw [zeroP ψ π e j.val hσ hρ hρ' v] at h
    have h' := colP ψ π e ha j hpos (j.val+1) (by omega) le_rfl hμ ν v
    simp only [show ¬ j.val+1 ≤ j.val by omega,if_false,beta ψ ha,inv_one,
      Units.val_one,one_mul] at h'
    exact h'.symm.trans h

  have z' (ν' : ((Fin j.val → A) → ℂ) →ₗ[ℂ] ℂ) (hν' : plus ν') (w : V) :
      ν' (fun x => ((ψ (x ⟨j.val-1,by omega⟩))⁻¹ : ℂˣ).val * Q (π (col j x) w)) = 0 := by
    have h := hu _ j.val hσ (addAvg j hpos hμ hν') w
    rw [hzero,LinearMap.zero_apply] at h
    have h' := colP ψ π e ha j hpos j.val le_rfl (by omega) hμ ν' w
    simp only [le_refl,if_true] at h'
    exact h'.symm.trans h.symm
  have hz : f = 0 := by
    refine kill (p:=p) ψ hc ht ha hj j.val f (loc π hs j v Q) per ν hν1 hν2 ?_
    intro a
    by_cases h : a = 0
    · subst a
      simpa only [Pi.zero_apply,map_zero,zero_mul,Finset.sum_const_zero,beta ψ ha,
        inv_one,Units.val_one,one_mul] using z
    exact move ψ π j hpos Q hi z' ν hν v a h
  have h := congrFun hz 0
  simpa only [f,Q,colZero,map_one,Module.End.one_apply,Pi.zero_apply,LinearMap.zero_apply] using h

include p hc ht ha hj hs he hcusp in
theorem build (hne : e ≠ 0) (r : ℕ) : ∃ μ, avg (T r) μ ∧ P ψ π e (r+1) μ ≠ 0 := by
  have start (r : ℕ) (hr : n ≤ r+1) : ∃ μ, avg (T r) μ ∧ P ψ π e (r+1) μ ≠ 0 := by
    let μ : (G A n → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj 1
    have h1 : T r (1 : G A n) := ⟨oneN,fun _ _ _ => rfl⟩
    have hμ : avg (T r) μ :=
      ⟨rfl,fun f hf => hf _ h1,fun u hu f => congrArg f (by rw [topLayer _ _ hr hu,one_mul])⟩
    refine ⟨μ,hμ,?_⟩
    have hp : P ψ π e (r+1) μ = e := by
      ext v
      change wt ψ π e (r+1) v 1 = _
      have h : adj (r+1) (1 : G A n) = 0 := (rad r (u:=1) (fun _ _ _ => rfl)).2
      simp [wt,h,beta ψ ha]
    rw [hp]
    exact hne
  induction d : n-r generalizing r with
  | zero => exact start r (by omega)
  | succ d ih =>
    by_cases h : n ≤ r+1
    · exact start r h
    obtain ⟨μ,hμ,hn⟩ := ih (r+1) (by omega)
    exact descend (p:=p) ψ π e hc ht ha hj hs he hcusp ⟨r+1,by omega⟩ (by simp) hμ hn
end MG