import Mathlib

theorem Conjectures.LanglandsBridges.AdelicCoherentOrbitWitness : (by
  classical
  exact
    ∀ (I : Type) (G : I → Type) [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
      [∀ i, IsTopologicalGroup (G i)] (K : ∀ i, Subgroup (G i))
      (V : Type) [AddCommGroup V] [Module ℂ V] (U : Set I)
      (ρ : Representation ℂ (RestrictedProduct G (fun i => (K i : Set (G i))) Filter.cofinite) V)
      (x : V),
      x ≠ 0 → (∀ i, IsOpen (K i : Set (G i))) →
      (∀ y : V, IsLocallyConstant (fun a => ρ a y)) →
      (∀ i ∈ U, ∀ z : V, z ≠ 0 → ∃ (n : ℕ) (c : Fin n → ℂ) (g : Fin n → G i),
        let y := ∑ r, c r • ρ (RestrictedProduct.mulSingle K i (g r)) z
        y ≠ 0 ∧ ∀ k ∈ K i, ρ (RestrictedProduct.mulSingle K i k) y = y) →
      ∃ (n : ℕ) (c : Fin n → ℂ)
        (g : Fin n → RestrictedProduct G (fun i => (K i : Set (G i))) Filter.cofinite),
        (∀ r, ∀ i ∉ U, g r i = 1) ∧
        let y := ∑ r, c r • ρ (g r) x
        y ≠ 0 ∧ (∀ T : Module.End ℂ V,
          (∀ i ∈ U, ∀ b : G i, Commute T (ρ (RestrictedProduct.mulSingle K i b))) →
          ∀ c : ℂ, T x = c • x → T y = c • y) ∧
        ∀ a : RestrictedProduct G (fun i => (K i : Set (G i))) Filter.cofinite,
          (∀ i ∈ U, a i ∈ K i) → (∀ i ∉ U, a i = 1) → ρ a y = y) := by
  classical
  intro I G _ _ _ K V _ _ U ρ x hx o smooth choose
  let A := RestrictedProduct G (fun i => (K i : Set (G i))) Filter.cofinite
  let emb : (∀ i, K i) → A := fun z => ⟨fun i => (z i).val,Filter.Eventually.of_forall (fun i => (z i).property)⟩
  have ce : Continuous emb := by
    exact (RestrictedProduct.continuous_inclusion (R:=G) (A:=fun i => (K i : Set (G i)))
      (show Filter.cofinite ≤ ⊤ from le_top)).comp RestrictedProduct.homeoTop.continuous
  have neig : {z | ρ (emb z) x = x} ∈ nhds (1 : ∀ i, K i) := by
    apply ((IsLocallyConstant.iff_isOpen_fiber.mp ((smooth x).comp_continuous ce)) x).mem_nhds
    change ρ (1 : A) x = x
    rw [map_one];rfl
  rw [nhds_pi,Filter.mem_pi'] at neig
  obtain ⟨S,t,ht,hsub⟩ := neig
  let stable := fun (s : Finset I) (z : V) => ∀ a : A, (∀ i, a i ∈ K i) →
    (∀ i ∉ U, a i = 1) → (∀ i ∈ s, a i = 1) → ρ a z = z
  have init : stable S x := by
    intro a ka _ ha
    let b : ∀ i, K i := fun i => ⟨a i,ka i⟩
    have hb : b ∈ Set.pi (↑S) t := by
      intro i hi
      have e : b i = (1 : ∀ i, K i) i := Subtype.ext (ha i hi)
      rw [e];exact mem_of_mem_nhds (ht i)
    exact hsub hb
  let P := fun z : V => (∃ (m : ℕ) (c : Fin m → ℂ) (g : Fin m → A),
      (∀ j, ∀ i ∉ U, g j i = 1) ∧ z = ∑ j, c j • ρ (g j) x) ∧
    ∀ T : Module.End ℂ V, (∀ i ∈ U, ∀ b : G i, Commute T (ρ (RestrictedProduct.mulSingle K i b))) →
      ∀ c : ℂ, T x = c • x → T z = c • z
  have px : P x := by
    exact ⟨⟨1,fun _ => 1,fun _ => 1,fun _ _ _ => rfl,by simp⟩,fun _ _ _ h => h⟩
  have step (z : V) (hz : P z) (i : I) (hi : i ∈ U) (n : ℕ) (c : Fin n → ℂ)
      (g : Fin n → G i) : P (∑ j, c j • ρ (RestrictedProduct.mulSingle K i (g j)) z) := by
    obtain ⟨⟨m,d,b,hb,e⟩,hT⟩ := hz
    constructor
    · let a := fun j => RestrictedProduct.mulSingle K i (g j)
      let f : Fin n × Fin m ≃ Fin (n*m) := finProdFinEquiv
      refine ⟨n*m,fun t => c (f.symm t).1 * d (f.symm t).2,
        fun t => a (f.symm t).1 * b (f.symm t).2,?_,?_⟩
      · intro j k hk
        have ne : k ≠ i := fun e => hk (e.symm ▸ hi)
        change a (f.symm j).1 k * b (f.symm j).2 k = 1
        simp [a,hb _ k hk,ne]
      · rw [e,← Equiv.sum_comp f,Fintype.sum_prod_type]
        simp only [a,map_sum,Finset.smul_sum,map_smul,Equiv.symm_apply_apply,
          map_mul,Module.End.mul_apply,mul_smul]
    · intro T ht c' e'
      rw [map_sum,Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul,← Module.End.mul_apply,(ht i hi (g j)).eq,Module.End.mul_apply,
        hT T ht c' e',map_smul,smul_comm]
  have main (s : Finset I) (z : V) (nz : z ≠ 0) (pz : P z) (sz : stable s z) :
      ∃ y, y ≠ 0 ∧ P y ∧ stable ∅ y := by
    induction s using Finset.induction_on generalizing z with
    | empty => exact ⟨z,nz,pz,sz⟩
    | @insert i s his ih =>
      by_cases hi : i ∈ U
      · obtain ⟨n,c,g,ne,fix⟩ := choose i hi z nz
        let a := fun b => RestrictedProduct.mulSingle K i b
        let y := ∑ j, c j • ρ (a (g j)) z
        apply ih y ne (step z pz i hi n c g)
        intro b kb out hb
        let d := b * (a (b i))⁻¹
        have di : d i = 1 := by change b i * (a (b i) i)⁻¹ = 1;simp [a]
        have de (j : I) (hj : j ≠ i) : d j = b j := by change b j * (a (b i) j)⁻¹ = b j;simp [a,hj]
        have dz : ρ d z = z := by
          apply sz
          · intro j
            by_cases h : j = i
            · subst j;rw [di];exact (K i).one_mem
            · rw [de j h];exact kb j
          · intro j hj
            rw [de j (fun e => hj (e.symm ▸ hi)),out _ hj]
          · intro j hj
            rcases Finset.mem_insert.mp hj with rfl|he
            · exact di
            · rw [de _ (fun e => his (e ▸ he)),hb _ he]
        have dy : ρ d y = y := by
          dsimp only [y]
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro j _
          have com : d * a (g j) = a (g j) * d := by
            apply RestrictedProduct.ext
            intro k
            by_cases h : k = i
            · subst k
              change d i * a (g j) i = a (g j) i * d i
              rw [di,one_mul,mul_one]
            · change d k * a (g j) k = a (g j) k * d k
              simp [a,h]
          rw [map_smul,← Module.End.mul_apply,← map_mul,com,map_mul,Module.End.mul_apply,dz]
        have eq : b = d * a (b i) := (inv_mul_cancel_right _ _).symm
        calc
          _ = ρ (d * a (b i)) y := congrArg (fun q => ρ q y) eq
          _ = _ := by rw [map_mul,Module.End.mul_apply,show ρ (a (b i)) y = y from fix _ (kb i),dy]
      · apply ih z nz pz
        intro a ka oa ha
        exact sz a ka oa (fun j h => (Finset.mem_insert.mp h).elim
          (fun e => e.symm ▸ oa i hi) (ha j))
  obtain ⟨y,ny,⟨⟨m,c,g,hg,rfl⟩,e⟩,fix⟩ := main S x hx px init
  refine ⟨m,c,g,hg,ny,e,?_⟩
  intro b hb ob
  refine fix b (fun i => ?_) ob (by simp)
  by_cases h : i ∈ U
  · exact hb i h
  · rw [ob i h];exact (K i).one_mem
