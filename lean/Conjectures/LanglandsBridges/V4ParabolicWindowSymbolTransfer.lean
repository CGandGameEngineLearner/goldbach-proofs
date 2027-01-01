import Conjectures.LanglandsBridges.V4ParabolicWindowSymbolTransfer.Window
import Conjectures.LanglandsBridges.V4ParabolicWindowSymbolTransfer.Generate
import Conjectures.LanglandsBridges.V4ParabolicWindowSymbolTransfer.Shift
import Conjectures.LanglandsBridges.V4ParabolicWindowSymbolTransfer.MatrixAux
import Conjectures.LanglandsBridges.V4ParabolicWindowSymbolTransfer.AverageAux

set_option maxHeartbeats 400000 in

theorem Conjectures.LanglandsBridges.V4ParabolicWindowSymbolTransfer : (by
  classical
  exact
    ∀ (A I V M : Type) [Group A] [Group M]
      (Δ D P : Subgroup A) (J : ℕ → Subgroup A)
      (Ω : ℕ → Type) (lab : ∀ t, A → Ω t)
      (R : I → Finset A) (c : I → ℂ) (reps : ℕ → A → Finset A)
      (S : ℕ → Set I) (ht : ∀ t, Ω t → ℕ)
      (π : P →* M) (χ : M →* ℂˣ) (f : M → ℂ)
      (z : P) (α : ℂˣ) (r : ∀ i, ↥(R i) → P)
      (n : ℕ) (o : Fin n) (v₀ : V) (K : V → Type) [∀ v, Field (K v)]
      (ν : ∀ v, K v → ℤ) (ρ : ∀ v, A →* Matrix (Fin n) (Fin n) (K v))
      (b : Fin n → K v₀),
    let H := MvPolynomial I ℂ
    let ev : H →ₐ[ℂ] ℂ := MvPolynomial.aeval c
    let F := fun p : P => (χ (π p)).val * f (π p)
    let X := fun t : ℕ => Ω t →₀ ℂ
    let δ := fun (t : ℕ) (x : A) => (Finsupp.single (lab t x) 1 : X t)
    let avg := fun (t : ℕ) (x g : A) => ∑ a∈reps t g, δ 0 (x*a*g)
    J 0 = D → S 0 = Set.univ →
    (∀ t, Function.Surjective (lab t)) →
    (∀ t x y, lab t x = lab t y ↔ ∃ γ∈Δ, ∃ a∈J t, y = γ*x*a) →
    (∀ t g, (∀ a∈reps t g, a∈J t) ∧
      ∀ h∈J t, ∃! a : ↥(reps t g), (a.val*g)⁻¹*(h*g)∈D) →
    (∀ t, ∀ i∈S t, ∀ a∈J t, ∃ e : Equiv.Perm ↥(R i),
      ∀ h : ↥(R i), (e h).val⁻¹ * a * h.val ∈ J t) →
    (∀ i j x, (∑ a∈R i, ∑ b∈R j, δ 0 (x*a*b)) =
      ∑ b∈R j, ∑ a∈R i, δ 0 (x*b*a)) →
    (∀ t, ∀ i∈S t, ∀ x g, (∑ a∈R i, avg t (x*a) g) =
      ∑ h∈reps t g, ∑ a∈R i, δ 0 (x*h*g*a)) →
    (∀ t, {y | ht t y = 0}.Finite ∧
      ∀ N : ℕ, 0 < N → ∀ u : Ω t → ℂ,
        (∀ y, ht t y ≠ N → u y = 0) →
        (∀ i∈S t, ∀ x, ht t (lab t x) < N →
          (∀ a∈R i, ht t (lab t (x*a)) ≤ N) →
          (∑ a∈R i, u (lab t (x*a))) = 0) → u = 0) →
    (∃ γ∈Δ, γ ∉ P) →
    (∀ v x y, x ≠ 0 → y ≠ 0 → ν v (x*y) = ν v x + ν v y) →
    (∀ γ∈Δ, γ ∉ P → ∃ i : Fin n, i ≠ o ∧
      (∀ v, ρ v γ i o ≠ 0) ∧ ∃ E : Finset V, ∀ T : Finset V, E ⊆ T →
        (∑ v∈T, ν v (ρ v γ i o)) = 0) →
    (∀ x y : P, ∃ B : V →₀ ℕ, ∀ d∈D, ∀ v i,
      let a := ρ v (x.val*d*y.val⁻¹) i o
      a ≠ 0 → -(B v : ℤ) ≤ ν v a) →
    (∀ v, v ≠ v₀ → ρ v z.val = 1) →
    ρ v₀ z.val = Matrix.diagonal b → (∀ i, b i ≠ 0) →
    (∀ i, i ≠ o → ν v₀ (b o) < ν v₀ (b i)) →
    F 1 = 1 → (∀ x, F (z*x) = α.val * F x) →
    (∀ a : P, a.val∈Δ → ∀ x, F (a*x) = F x) →
    (∀ a : P, a.val∈D → ∀ x, F (x*a) = F x) →
    (∀ i, ∀ a : ↥(R i), (r i a).val⁻¹ * a.val ∈ D) →
    (∀ i x, (∑ a : ↥(R i), F (x*r i a)) = c i * F x) →
    (∀ T : Finset P, ∃ N : ℕ, ∀ m ≥ N, ∀ x∈T, ∀ y∈T,
      ∀ γ∈Δ, ∀ d∈D, (z^m*x).val = γ*(z^m*y).val*d → γ∈P) ∧
    ∃ mh : Module H (X 0),
      letI := mh
      IsScalarTower ℂ H (X 0) ∧
      Module.Finite H (X 0) ∧ Submodule.span ℂ (Set.range (δ 0)) = ⊤ ∧
      (∀ i x, (MvPolynomial.X i : H) • δ 0 x = ∑ a∈R i, δ 0 (x*a)) ∧
      (∀ T : Finset I, ∀ N : ℕ, ∃ m : ℕ, ∃ η : Module.Dual ℂ (X 0),
        ∀ p q : H, p.vars ⊆ T → p.totalDegree ≤ N → q.totalDegree ≤ 0 →
          η ((p*q) • δ 0 ((z^m).val)) = ev (p*q)) ∧
      (∀ t, ∃ (d : ℕ) (p : A → Fin d → H) (u : Fin d → A → X 0),
        d = Set.ncard {y | ht t y = 0} ∧ ∀ x g, avg t x g = ∑ j, p x j • u j g) ∧
      ∃ η : Module.Dual ℂ (X 0), η ≠ 0 ∧
        ∀ p : H, ∀ x : X 0, η (p • x) = ev p * η x) := by
  classical
  intro A I V M _ _ Δ D P J Ω lab R c reps S ht π χ f z α r n o v₀ K _ ν ρ b H ev F X δ avg
    hJ hS honto hl hr hp hc hmix hg _ hm hγ hb hz hzb hne hlt h1 hF ha hd hR he
  have sep := PWS.separate Δ D P z n o v₀ K ν ρ b hm hγ hb hz hzb hne hlt
  refine ⟨sep,?_⟩
  have l0 := hl 0
  rw [hJ] at l0
  have hperm (i : I) : ∀ a∈D, ∃ e : Equiv.Perm ↥(R i),
      ∀ h : ↥(R i), (e h).val⁻¹ * a * h.val ∈ D := by
    rw [← hJ]
    exact hp 0 i (by rw [hS]; trivial)
  obtain ⟨m,hm,hs,hx⟩ := PWS.act Δ D (lab 0) R (honto 0) l0 hperm hc
  letI : Module H (X 0) := m
  letI : IsScalarTower ℂ H (X 0) := hm
  have hX : ∀ i x, (MvPolynomial.X i : H) • δ 0 x = ∑ a∈R i, δ 0 (x*a) := hx
  have hδ (x y : A) (h : lab 0 x = lab 0 y) : δ 0 x = δ 0 y := by
    simp only [δ,h]
  haveI hfinite : Module.Finite H (X 0) := by
    obtain ⟨d,p,u,_,hu⟩ := PWS.generate (lab 0) (honto 0) R (S 0) (ht 0) (hg 0) (δ 0)
      hδ (fun i _ => hX i)
    refine ⟨Submodule.fg_iff_exists_fin_generating_family.mpr ⟨d,u,?_⟩⟩
    have hle : Submodule.span ℂ (Set.range (δ 0)) ≤
        (Submodule.span H (Set.range u)).restrictScalars ℂ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x,rfl⟩
      rw [hu]
      exact (Submodule.mem_span_range_iff_exists_fun H).mpr ⟨p x,rfl⟩
    exact (Submodule.restrictScalars_eq_top_iff ℂ _ _).mp
      (top_unique (show ⊤ ≤ _ from (show Submodule.span ℂ (Set.range (δ 0)) = ⊤ from hs) ▸ hle))
  have hn : ∀ T : Finset I, ∀ N : ℕ, ∃ k : ℕ, ∃ η : Module.Dual ℂ (X 0),
      ∀ p q : H, p.vars ⊆ T → p.totalDegree ≤ N → q.totalDegree ≤ 0 →
        η ((p*q) • δ 0 ((z^k).val)) = ev (p*q) := by
    have hw := PWS.window r c (fun k x => δ 0 (z^k*x).val) F h1
      (PWS.recurse Δ D P (lab 0) l0 z R r hR hx) he
      (PWS.interpolate Δ D P (lab 0) l0 z F α hF ha hd sep)
    simpa only [mul_one] using hw
  refine ⟨m,hm,hfinite,hs,hX,hn,?_,PWS.eigen c (fun k => δ 0 (z^k).val) hn⟩
  intro t
  have hw : ∀ x y, lab t x = lab t y → avg t x = avg t y := by
    intro x y h
    funext g
    exact PWS.average Δ D (J t) (lab t) (δ 0) (reps t) (hl t)
      (fun γ hγ a ha x => hδ _ _ ((l0 _ _).mpr ⟨γ,hγ,a,ha,rfl⟩).symm) (hr t) x y h g
  have ha' : ∀ i∈S t, ∀ x, (MvPolynomial.X i : H) • avg t x = ∑ a∈R i, avg t (x*a) := by
    intro i hi x
    funext g
    rw [Pi.smul_apply,Finset.sum_apply,hmix t i hi x g]
    change (MvPolynomial.X i : H) • (∑ h∈reps t g, δ 0 (x*h*g)) = _
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun h _ => hX i _
  obtain ⟨d,p,u,hde,hpu⟩ := PWS.generate (lab t) (honto t) R (S t) (ht t) (hg t) (avg t) hw ha'
  refine ⟨d,p,u,hde,fun x g => ?_⟩
  simpa only [Finset.sum_apply,Pi.smul_apply] using congrFun (hpu x) g
