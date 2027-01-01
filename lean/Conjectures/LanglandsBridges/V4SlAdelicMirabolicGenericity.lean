import Mathlib
import Conjectures.LanglandsBridges.V4SlAdelicMirabolicGenericity.Solve

theorem Conjectures.LanglandsBridges.V4SlAdelicMirabolicGenericity : (by
  classical
  exact
    ∀ (p n : ℕ) [Fact p.Prime] (F A V : Type)
      [Field F] [CharP F p] [CommRing A] [Nontrivial A] [Algebra F A]
      [TopologicalSpace A] [T2Space A] [IsTopologicalRing A]
      [AddCommGroup V] [Module ℂ V],
    let M := Matrix (Fin n) (Fin n) A
    let G := Mˣ
    let j := algebraMap F A
    let rat := fun g : G => ∀ i h, g.val i h ∈ Set.range j
    let N := fun g : G => ∀ i h, h ≤ i → g.val i h = (1 : M) i h
    let R := fun (r : ℕ) (g : G) => ∀ i h : Fin n,
      (r ≤ i.val ∨ h.val < r) → g.val i h = (1 : M) i h
    let avg := fun (H : G → Prop) (μ : (G → ℂ) →ₗ[ℂ] ℂ) =>
      μ (fun _ => 1) = 1 ∧ (∀ f, (∀ g, H g → f g = 0) → μ f = 0) ∧
      (∀ u, H u → ∀ f, μ (fun x => f (x*u)) = μ f)
    ∀ (ψ : A → ℂˣ) (π : Representation ℂ G V) (e : V →ₗ[ℂ] ℂ),
    let θ := fun u : G => ψ (∑ i : Fin n, ∑ h : Fin n,
      if i.val + 1 = h.val then u.val i h else 0)
    2 ≤ n → (∃ C : Set A, IsCompact C ∧ ∀ x : A, ∃ a : F, x - j a ∈ C) →
    IsLocallyConstant ψ → (∀ x y, ψ (x+y) = ψ x * ψ y) →
    (∀ x : A, (∀ a : F, ψ (j a * x) = 1) ↔ x ∈ Set.range j) →
    (∀ v : V, ∃ B : Set M, IsOpen B ∧ 1 ∈ B ∧ ∀ u : G, N u → u.val ∈ B → π u v = v) →
    e ≠ 0 → (∀ g, rat g → ∀ v, e (π g v) = e v) →
    (∀ r : ℕ, 0 < r → r < n → ∃ μ, avg (R r) μ ∧ ∀ v, μ (fun u => e (π u v)) = 0) →
    ∃ L : V →ₗ[ℂ] ℂ, L ≠ 0 ∧ (∀ u, N u → ∀ v, L (π u v) = (θ u : ℂ) * L v) ∧
      (∃ μ, avg N μ) ∧
      ∀ μ, avg N μ → ∀ v, L v = μ (fun u => ((θ u)⁻¹ : ℂˣ).val * e (π u v))) := by
  classical
  intro p n _ F A V _ _ _ _ _ _ _ _ _ _ M G j rat N R avg ψ π e θ hn hc ht ha hj hs hne he hcusp
  have hN : MG.T (A:=A) (n:=n) 0 = N := by
    funext g; apply propext
    exact ⟨fun h => h.1,fun h => ⟨h, fun i t ht' => h i t (by omega)⟩⟩
  have hθ : θ = fun u => ψ (MG.adj 1 u) := by
    funext g
    unfold θ MG.adj
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro t _
    split_ifs <;> first | rfl | omega
  obtain ⟨μ,hμ,hP⟩ := MG.build (p:=p) ψ π e hc ht ha hj hs he hcusp hne 0
  have hNμ : MG.avg MG.N μ := by rw [hN] at hμ; exact hμ
  rw [hθ]
  refine ⟨MG.P ψ π e 1 μ,hP,MG.finalP ψ π e ha hNμ,⟨μ,hNμ⟩,?_⟩
  intro ν hν v
  have hν' : MG.avg (MG.T 0) ν := by rw [hN]; exact hν
  exact MG.uniP (p:=p) ψ π e hc ht ha hj hs he 0 1 hμ hν' v
