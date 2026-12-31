import Mathlib
import Conjectures.LanglandsBridges.BridgeGlobalExcursionEigenpacket.Eigen
import Conjectures.LanglandsBridges.BridgeGlobalExcursionEigenpacket.Points
import Conjectures.LanglandsBridges.BridgeGlobalExcursionEigenpacket.Uniqueness

theorem Conjectures.LanglandsBridges.BridgeGlobalExcursionEigenpacket : (by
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
    ∀ (R : Type) [CommRing R] [Algebra k R]
      (D : ∀ m, (Fin m → Γ) → (I m) →ₐ[k] R) (τ : Γ → R),
    (∀ m (y : Fin m → Γ) l (w : Fin l → List (Fin m)) (f : I l) (u : I m),
      (∀ x : X m, u.val x = f.val (fun j => ((w j).map x).prod)) →
      D m y u = D l (fun j => ((w j).map y).prod) f) →
    (∀ (a : P → k), ∃ f : I 1, (∀ x : X 1, f.val x = a (p (x 0))) ∧
      ∀ γ, D 1 (fun _ => γ) f = algebraMap k R (a (δ γ))) →
    (∃ f : I 1, (∀ x : X 1, f.val x = Matrix.trace (x 0).val.val) ∧
      ∀ γ, D 1 (fun _ => γ) f = τ γ) →
    ∀ (V Z J : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      [AddCommGroup Z] [Module k Z] [FiniteDimensional k Z]
      (A : J → Module.End k Z) (T : J → Module.End k V) (S : R →ₐ[k] Module.End k V),
    (∀ B : Submodule k Z, (∀ i z, z ∈ B → A i z ∈ B) → B = ⊥ ∨ B = ⊤) →
    (∃ e : Z →ₗ[k] V, e ≠ 0 ∧ ∀ i z, e (A i z) = T i (e z)) →
    (∀ r i, Commute (S r) (T i)) →
    ∀ [TopologicalSpace k] [T2Space k] [IsTopologicalRing k]
      (E : Subfield k) [Algebra.IsAlgebraic E k],
    (∀ (v : V) (d : Module.Dual k V), Continuous (fun γ => d (S (τ γ) v)) ∧
      ∃ L : IntermediateField E k, FiniteDimensional E L ∧ ∀ γ, d (S (τ γ) v) ∈ L) →
    let good := fun σ : Γ →* H =>
      let B := Algebra.adjoin k (Set.range (fun γ => (σ γ).val.val))
      ∀ a ∈ B, (∀ b ∈ B, Matrix.trace (a*b) = 0) → a = 0
    let realizes := fun (χ : R →ₐ[k] k) (σ : Γ →* H) =>
      ∀ m (y : Fin m → Γ) (f : I m), f.val (fun i => σ (y i)) = χ (D m y f)
    ∃ (χ : R →ₐ[k] k) (σ : Γ →* H) (e : Z →ₗ[k] V),
      e ≠ 0 ∧ Function.Injective e ∧ (∀ i z, e (A i z) = T i (e z)) ∧
      (∀ r z, S r (e z) = χ r • e z) ∧
      (∀ i r, T i = S r → ∀ z, A i z = χ r • z) ∧
      (∀ γ, p (σ γ) = δ γ) ∧ good σ ∧ realizes χ σ ∧
      Continuous (fun γ => (σ γ).val.val) ∧
      (∃ L : IntermediateField E k, FiniteDimensional E L ∧
        ∀ γ i j, (σ γ).val.val i j ∈ L) ∧
      ∀ σ' : Γ →* H, good σ' → realizes χ σ' →
        ∃ g ∈ p.ker, ∀ γ, g * σ γ * g⁻¹ = σ' γ) := by
  classical
  intro k _ _ _ n M H val hc hr K le hn fi kc Γ P _ _ _ _ _ p δ _ hp X reg inv I hI
    R _ _ D τ hw cmp ht V Z J _ _ _ _ _ _ A T S irr he comm _ _ _ E _ cont good realizes
  obtain ⟨χ,e,ne,inj,intw,eig,scal,ct,fld⟩ := GTable.common τ A T S irr he comm E cont
  have points := GTable.represent k n H hc hr K le hn fi kc p hp I hI
  let F := fun l => (I l : Set ((Fin l → H) → k))
  let ev (l : ℕ) (y : Fin l → Γ) (f : (Fin l → H) → k) :=
    if h : f ∈ I l then χ (D l y ⟨f,h⟩) else 0
  have hev (l) (y : Fin l → Γ) (f : I l) : ev l y f.val = χ (D l y f) := by
    simp only [ev,dif_pos f.property]
  have hi : ∀ l, ∀ f ∈ F l, ∀ x : Fin l → H, ∀ g ∈ p.ker,
      f (fun j => g * x j * g⁻¹) = f x :=
    fun l f hf x g hg => ((hI l f).mp hf).2 g hg x
  have repr (l : ℕ) (y : Fin l → Γ) :
      ∃ x : Fin l → H, GTable.Good (GTable.r H) x ∧ GTable.Fits F ev y x := by
    obtain ⟨x,gx,hx,_⟩ := points l (χ.comp (D l y))
    refine ⟨x,gx,fun f hf => ?_⟩
    exact (hx ⟨f,hf⟩).symm.trans (hev l y ⟨f,hf⟩).symm
  obtain ⟨word,comp,tr⟩ := GTable.wordFits H p δ I hI D τ hw cmp ht χ ev hev
  have sep := GTable.sep H p I points
  have tab := GTable.table (GTable.r H) p δ (fun γ => χ (τ γ)) F ev (GTable.rinj H)
    repr word comp tr
  obtain ⟨σ,hs,red,trace,all⟩ := ExcLabel.glue (GTable.r H) p δ (fun γ => χ (τ γ))
    F ev (GTable.rinj H) hi sep tab
  obtain ⟨continuous,field⟩ := GTable.realize (GTable.r H) E (fun γ => χ (τ γ)) σ
    (GTable.rinj H) ct fld red trace
  have gs : good σ := GTable.good_of_red H σ red
  have rs : realizes χ σ := fun l y f => (all l y _ f.property).trans (hev l y f)
  refine ⟨χ,σ,e,ne,inj,intw,eig,scal,hs,gs,rs,continuous,field,?_⟩
  intro σ' gt rt
  apply GTable.uniqueGlobal (GTable.r H) p F (GTable.rinj H) sep σ σ' gs gt
  intro l y f hf
  exact (rs l y ⟨f,hf⟩).trans (rt l y ⟨f,hf⟩).symm
