import Conjectures.LanglandsBridges.BridgeReductiveOrbitDescent.ReduceT
import Conjectures.LanglandsBridges.BridgeReductiveOrbitDescent.FieldT

theorem Conjectures.LanglandsBridges.BridgeReductiveOrbitDescent : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (n m : ℕ),
    let M := Matrix (Fin n) (Fin n) k
    ∀ H : Subgroup Mˣ,
    let val := fun (g : Mˣ) (p : MvPolynomial (Fin n × Fin n) k) =>
      MvPolynomial.eval (fun t => g.val t.1 t.2) p
    (∀ g : Mˣ, (∀ p, (∀ h : H, val h.val p = 0) → val g p = 0) → g ∈ H) →
    (∀ N : Subgroup H, N.Normal → (∀ u : N, IsNilpotent (u.val.val.val - 1)) → N = ⊥) →
    ∀ A : Fin m → H,
    let conj := fun (g : Mˣ) (i : Fin m) => g.val * (A i).val.val * (↑(g⁻¹) : M)
    let ev := fun (B : Fin m → M) (f : MvPolynomial (Fin m × Fin n × Fin n) k) =>
      MvPolynomial.eval (fun t => B t.1 t.2.1 t.2.2) f
    let cl := fun (K : Subgroup Mˣ) (B : Fin m → M) =>
      ∀ f, (∀ g : K, ev (conj g.val) f = 0) → ev B f = 0
    let closedOrb := fun K : Subgroup Mˣ => ∀ B, cl K B → ∃ g : K, conj g.val = B
    closedOrb ⊤ → closedOrb H) := by
  intro k _ _ _ n m M H val hH hr A conj ev cl closedOrb hh B hb
  have hc : ∀ g : (ODesc.Mat k n)ˣ, ODesc.Zcl (ODesc.pts H) (ODesc.mat g.val) → g ∈ H := by
    intro g hg
    apply hH
    intro p hp
    apply hg
    rintro _ ⟨u,rfl⟩
    exact hp u
  obtain ⟨g,hg⟩ := hh B (by
    intro p hp
    apply hb
    intro u
    exact hp ⟨u.val,Subgroup.mem_top _⟩)
  subst B
  let a := fun i => (A i).val.val
  let b := ODesc.conjT g.val a
  have hcl : ODesc.Zcl (ODesc.orb H a) (ODesc.tup b) := by
    intro p hp
    apply hb
    intro u
    exact hp _ ⟨u,rfl⟩
  have hv := ODesc.reduceT H hc hr A g.val hcl
  have hloc := ODesc.germ (ODesc.orb H a) (ODesc.orb H b) (ODesc.tup b) (ODesc.selfMem H b) hcl (by
    intro v ht
    obtain ⟨Y,hy,he⟩ := hv v ht
    obtain ⟨w,hw,hw'⟩ := ODesc.fieldT H b Y hy
    exact ⟨w,fun i => (hw i).trans (he i).symm, hw'⟩)
  obtain ⟨u,hu⟩ := ODesc.meet H hc a b hcl hloc
  exact ⟨u,ODesc.tupInj hu⟩
