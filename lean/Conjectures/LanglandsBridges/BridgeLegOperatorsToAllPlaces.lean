import Mathlib
import Conjectures.LanglandsBridges.BridgeLegOperatorsToAllPlaces.Operators

theorem Conjectures.LanglandsBridges.BridgeLegOperatorsToAllPlaces : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (n : ℕ),
    let M := Matrix (Fin n) (Fin n) k
    ∀ H : Subgroup Mˣ,
    let val := fun (g : Mˣ) (p : MvPolynomial (Fin n × Fin n) k) =>
      MvPolynomial.eval (fun t => g.val t.1 t.2) p
    (∀ g : Mˣ, (∀ p, (∀ h : H, val h.val p = 0) → val g p = 0) → g ∈ H) →
    (∀ N : Subgroup H, N.Normal → (∀ u : N, IsNilpotent (u.val.val.val - 1)) → N = ⊥) →
    ∀ K : Subgroup Mˣ, K ≤ H → (K.subgroupOf H).Normal →
      (K.subgroupOf H).FiniteIndex →
      (∀ g : Mˣ, (∀ p, (∀ u : K, val u.val p = 0) → val g p = 0) → g ∈ K) →
    ∀ (Γ P : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [Group P] [Finite P]
      (p : H →* P) (δ : Γ →* P), Function.Surjective p →
    (∀ h : H, p h = 1 ↔ h.val ∈ K) →
    let X := fun m : ℕ => Fin m → H
    let reg := fun (m : ℕ) (f : X m → k) =>
      ∃ q : MvPolynomial (Bool × Fin m × Fin n × Fin n) k,
        ∀ x : X m, f x = MvPolynomial.eval (fun t =>
          (if t.1 then (x t.2.1).val.val else (↑((x t.2.1).val⁻¹) : M)) t.2.2.1 t.2.2.2) q
    let inv := fun (m : ℕ) (f : X m → k) =>
      ∀ g ∈ p.ker, ∀ x : X m, f (fun j => g * x j * g⁻¹) = f x
    ∀ (I : ∀ m, Subalgebra k (X m → k)),
    (∀ m f, f ∈ I m ↔ reg m f ∧ inv m f) →
    ∀ (V Z J : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      [AddCommGroup Z] [Module k Z] [FiniteDimensional k Z]
      (A : J → Module.End k Z) (T : J → Module.End k V),
    (∀ B : Submodule k Z, (∀ i z, z ∈ B → A i z ∈ B) → B = ⊥ ∨ B = ⊤) →
    (∃ e : Z →ₗ[k] V, e ≠ 0 ∧ ∀ i z, e (A i z) = T i (e z)) →
    ∀ (U W : ℕ → Type) [∀ m, AddCommGroup (U m)] [∀ m, Module k (U m)]
      [∀ m, AddCommGroup (W m)] [∀ m, Module k (W m)]
      (c : ∀ m, V →ₗ[k] U m) (sp : ∀ m, U m ≃ₗ[k] W m)
      (ρ : ∀ m, Representation k (Fin m → Γ) (W m))
      (b : ∀ m, I m →ₗ[k] U m →ₗ[k] V) (T' : ∀ m, J → Module.End k (W m)),
    (∀ m i v, T' m i (sp m (c m v)) = sp m (c m (T i v))) →
    (∀ m i f w, T i (b m f ((sp m).symm w)) = b m f ((sp m).symm (T' m i w))) →
    (∀ m i y, Commute (T' m i) (ρ m y)) →
    let op := fun m (y : Fin m → Γ) (f : I m) =>
      (b m f).comp ((sp m).symm.toLinearMap.comp ((ρ m y).comp ((sp m).toLinearMap.comp (c m))))
    op 0 1 1 = 1 →
    (∀ m l (s : Fin l → Option (Fin m)) (f : I l) (u : I m),
      (∀ x : X m, u.val x = f.val (fun i => (s i).elim 1 x)) →
      ∀ y : Fin m → Γ, op m y u = op l (fun i => (s i).elim 1 y) f) →
    (∀ m (i j : Fin m) (f : I (m+1)) (u : I m),
      (∀ x : X m, u.val x = f.val (Fin.cons (α := fun _ => H) (x i * x j) x)) →
      ∀ y : Fin m → Γ, op m y u = op (m+1) (Fin.cons (α := fun _ => Γ) (y i * y j) y) f) →
    (∀ m l (f : I m) (g : I l) (u : I (m+l)),
      (∀ (x : X m) (z : X l), u.val (Fin.append x z) = f.val x * g.val z) →
      ∀ (y : Fin m → Γ) (w : Fin l → Γ),
        op (m+l) (Fin.append y w) u = op m y f * op l w g) →
    (∀ a : P → k, ∃ f : I 1, (∀ x : X 1, f.val x = a (p (x 0))) ∧
      ∀ γ, op 1 (fun _ => γ) f = a (δ γ) • (1 : Module.End k V)) →
    ∀ (tr : I 1), (∀ x : X 1, tr.val x = Matrix.trace (x 0).val.val) →
    ∀ [TopologicalSpace k] [T2Space k] [IsTopologicalRing k]
      (E : Subfield k) [Algebra.IsAlgebraic E k],
    (∀ (v : V) (d : Module.Dual k V), Continuous (fun γ => d (op 1 (fun _ => γ) tr v)) ∧
      ∃ L : IntermediateField E k, FiniteDimensional E L ∧ ∀ γ, d (op 1 (fun _ => γ) tr v) ∈ L) →
    ∀ (Places : Type) (Fr : Places → Γ) (Tests : Places → Type)
      (test : ∀ v, Tests v → I 1) (idx : ∀ v, Tests v → J),
    (∀ v t, T (idx v t) = op 1 (fun _ => Fr v) (test v t)) →
    let good := fun σ : Γ →* H =>
      let B := Algebra.adjoin k (Set.range (fun γ => (σ γ).val.val))
      ∀ a ∈ B, (∀ d ∈ B, Matrix.trace (a*d) = 0) → a = 0
    let realizes := fun (e : Z →ₗ[k] V) (σ : Γ →* H) =>
      ∀ m (y : Fin m → Γ) (f : I m) z, op m y f (e z) = f.val (fun i => σ (y i)) • e z
    (∀ m y f l w g, Commute (op m y f) (op l w g)) ∧
    (∀ m (y : Fin m → Γ) l (w : Fin l → List (Fin m)) (f : I l) (u : I m),
      (∀ x : X m, u.val x = f.val (fun j => ((w j).map x).prod)) →
      op m y u = op l (fun j => ((w j).map y).prod) f) ∧
    ∃ (σ : Γ →* H) (e : Z →ₗ[k] V),
      e ≠ 0 ∧ Function.Injective e ∧ (∀ i z, e (A i z) = T i (e z)) ∧
      (∀ γ, p (σ γ) = δ γ) ∧ good σ ∧ realizes e σ ∧
      Continuous (fun γ => (σ γ).val.val) ∧
      (∃ L : IntermediateField E k, FiniteDimensional E L ∧
        ∀ γ i j, (σ γ).val.val i j ∈ L) ∧
      (∀ v t z, A (idx v t) z = (test v t).val (fun _ => σ (Fr v)) • z) ∧
      ∀ σ' : Γ →* H, good σ' → realizes e σ' →
        ∃ g ∈ p.ker, ∀ γ, g * σ γ * g⁻¹ = σ' γ) := by
  classical
  intro k _ _ _ n M H val hc hr K le hn fi kc Γ P _ _ _ _ _ p δ surj hp X reg inv I hI
    V Z J _ _ _ _ _ _ A T irr he U W _ _ _ _ c sp ρ b T' h1 h2 h3 op h0 proj cons tensor
    cmp tr htr _ _ _ E _ cont Places Fr Tests test idx localT good realizes
  have substI {m l : ℕ} (w : Fin l → List (Fin m)) (f : I l) :=
    GTable.word_subst H p I hI w f
  obtain ⟨ha,hs,ht⟩ := Leg1229.linear (Γ := Γ) I T U W c sp ρ b T' h1 h2 h3
  obtain ⟨ho,hm,comm⟩ := Leg1229.mult I op substI proj h0 tensor
  have hw := Leg1229.words I op substI proj cons
  refine ⟨comm,hw,?_⟩
  obtain ⟨R,D,cr,hT,hD⟩ := Leg1229.algebra I op T ha hs ht ho hm comm
  let _ : IsMulCommutative R := cr
  let _ : CommRing R := { (inferInstance : Ring R) with mul_comm := mul_comm' }
  let τ := fun γ => D 1 (fun _ => γ) tr
  have word (m : ℕ) (y : Fin m → Γ) (l : ℕ) (w : Fin l → List (Fin m)) (f : I l) (u : I m)
      (h : ∀ x : X m, u.val x = f.val (fun j => ((w j).map x).prod)) :
      D m y u = D l (fun j => ((w j).map y).prod) f := by
    apply Subtype.ext
    exact (hD m y u).trans ((hw m y l w f u h).trans (hD _ _ _).symm)
  have comp (a : P → k) : ∃ f : I 1, (∀ x : X 1, f.val x = a (p (x 0))) ∧
      ∀ γ, D 1 (fun _ => γ) f = algebraMap k R (a (δ γ)) := by
    obtain ⟨f,hf,df⟩ := cmp a
    refine ⟨f,hf,fun γ => Subtype.ext ?_⟩
    rw [Subalgebra.coe_algebraMap,Algebra.algebraMap_eq_smul_one]
    exact (hD _ _ _).trans (df γ)
  have ct (v : V) (d : Module.Dual k V) :
      Continuous (fun γ => d (R.val (τ γ) v)) ∧
      ∃ L : IntermediateField E k, FiniteDimensional E L ∧ ∀ γ, d (R.val (τ γ) v) ∈ L := by
    simp only [τ,hD]
    exact cont v d
  obtain ⟨χ,σ,e,ne,inj,intw,eig,scal,hσ,gs,rs,ctσ,fld,uniq⟩ :=
    GTable.globalPacket k n H hc hr K le hn fi kc Γ P p δ surj hp I hI R D τ word comp
      ⟨tr,htr,fun _ => rfl⟩ V Z J A T R.val irr he hT E ct
  refine ⟨σ,e,ne,inj,intw,hσ,gs,?_,ctσ,fld,?_,?_⟩
  · intro m y f z
    rw [rs,← hD,eig]
  · intro v t z
    rw [rs]
    exact scal _ _ ((localT v t).trans (hD _ _ _).symm) z
  intro σ' gt rt
  apply uniq σ' gt
  intro m y f
  obtain ⟨z,hz⟩ := DFunLike.ne_iff.mp ne
  have nz : e z ≠ 0 := hz
  apply smul_left_injective k nz
  exact (rt m y f z).symm.trans ((LinearMap.congr_fun (hD m y f).symm (e z)).trans (eig _ z))
