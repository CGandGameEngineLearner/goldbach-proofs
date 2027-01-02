-- Adapted from community proof Conjectures.LanglandsBridges.V4UnramifiedModelPolynomialAutomorphism.ConstModel.
-- Source revision afe1fd20889241f6745a09889971c369bf0420c9, original SHA256 339fa22c037c271962d693dda847cf1d24fa26f3e5ab6a99f6b0ab583233041f.
-- Adjusted import paths for the LiuV4 assembly.
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4SeparableTorusRootExtraction
import Conjectures.LanglandsBridges.V4SplitModelScalarExtension

namespace V4UMPA
noncomputable section
open MvPolynomial IsLocalRing

/-- Given a set `S ⊆ ℤ[σ]` and a field `K₀`, Hilbert's basis theorem gives a finite subset
`S_fin ⊆ K₀[σ]` cutting out the exact same zero locus over every `K₀`-algebra `R`. -/
lemma finset_eqs_of_set {σ : Type} [Fintype σ] (K₀ : Type) [Field K₀]
    (S : Set (MvPolynomial σ ℤ)) :
    ∃ S_fin : Finset (MvPolynomial σ K₀),
      (∀ f ∈ S, MvPolynomial.map (Int.castRingHom K₀) f ∈ Ideal.span (S_fin : Set _)) ∧
      (∀ g ∈ S_fin, g ∈ Ideal.span (MvPolynomial.map (Int.castRingHom K₀) '' S)) ∧
      ∀ (R : Type) [CommRing R] (φ : K₀ →+* R) (x : σ → R),
        (∀ f ∈ S, MvPolynomial.eval₂ (Int.castRingHom R) x f = 0) ↔
        (∀ g ∈ S_fin, MvPolynomial.eval₂ φ x g = 0) := by
  classical
  let ι : MvPolynomial σ ℤ →+* MvPolynomial σ K₀ := MvPolynomial.map (Int.castRingHom K₀)
  let I : Ideal (MvPolynomial σ K₀) := Ideal.span (ι '' S)
  obtain ⟨S_fin, hS_fin⟩ := IsNoetherian.noetherian I
  have hgen : Ideal.span (S_fin : Set (MvPolynomial σ K₀)) = I := hS_fin
  have hsub1 : ∀ f ∈ S, ι f ∈ Ideal.span (S_fin : Set _) := fun f hf => by
    rw [hgen]; exact Ideal.subset_span ⟨f, hf, rfl⟩
  have hsub2 : ∀ g ∈ S_fin, g ∈ I := fun g hg => by
    rw [← hgen]; exact Ideal.subset_span hg
  refine ⟨S_fin, hsub1, hsub2, fun R _ φ x => ⟨?_, ?_⟩⟩
  · intro hx g hg
    have hmem : g ∈ I := hsub2 g hg
    have hkill : ∀ p ∈ I, MvPolynomial.eval₂ φ x p = 0 := fun p hp =>
      Submodule.span_induction
        (by
          rintro _ ⟨f, hf, rfl⟩
          rw [MvPolynomial.eval₂_map]
          have hcomp : φ.comp (Int.castRingHom K₀) = Int.castRingHom R :=
            RingHom.ext_int _ _
          rw [hcomp]
          exact hx f hf)
        (by simp)
        (fun a b _ _ ha hb => by rw [MvPolynomial.eval₂_add, ha, hb, add_zero])
        (fun r a _ ha => by rw [smul_eq_mul, MvPolynomial.eval₂_mul, ha, mul_zero])
        hp
    exact hkill g hmem
  · intro hx f hf
    have hmem : ι f ∈ Ideal.span (S_fin : Set _) := hsub1 f hf
    have hkill : ∀ p ∈ Ideal.span (S_fin : Set _), MvPolynomial.eval₂ φ x p = 0 := fun p hp =>
      Submodule.span_induction
        (fun g hg => hx g hg)
        (by simp)
        (fun a b _ _ ha hb => by rw [MvPolynomial.eval₂_add, ha, hb, add_zero])
        (fun r a _ ha => by rw [smul_eq_mul, MvPolynomial.eval₂_mul, ha, mul_zero])
        hp
    have := hkill (ι f) hmem
    rw [MvPolynomial.eval₂_map] at this
    have hcomp : φ.comp (Int.castRingHom K₀) = Int.castRingHom R := RingHom.ext_int _ _
    rwa [hcomp] at this

/-- Irreducibility and reductivity descend along an embedding `ι : K₀ →+* B` of algebraically
closed fields for a matrix group cut out by integer equations `S`. -/
lemma irred_and_reductive_descend
    {K₀ B : Type} [Field K₀] [IsAlgClosed K₀] [Field B] [IsAlgClosed B]
    (ι : K₀ →+* B) {n : ℕ}
    (S : Set (MvPolynomial (ICv.Z (Fin n)) ℤ))
    (S_fin : Finset (MvPolynomial (ICv.Z (Fin n)) K₀))
    (hS_iff : ∀ (R : Type) [CommRing R] (φ : K₀ →+* R) (x : ICv.Z (Fin n) → R),
      (∀ f ∈ S, MvPolynomial.eval₂ (Int.castRingHom R) x f = 0) ↔
      (∀ g ∈ S_fin, MvPolynomial.eval₂ φ x g = 0))
    (G₀ : Subgroup (ICv.G (Fin n) K₀))
    (G : Subgroup (ICv.G (Fin n) B))
    (hG₀ : ∀ x, x ∈ G₀ ↔ ∀ f ∈ S, MvPolynomial.eval₂ (Int.castRingHom K₀) (ICv.coord x) f = 0)
    (hG : ∀ x, x ∈ G ↔ ∀ f ∈ S, MvPolynomial.eval₂ (Int.castRingHom B) (ICv.coord x) f = 0)
    (hirr : ∀ f g : MvPolynomial (ICv.Z (Fin n)) B,
      (∀ x ∈ G, MvPolynomial.eval (ICv.coord x) (f * g) = 0) →
      (∀ x ∈ G, MvPolynomial.eval (ICv.coord x) f = 0) ∨
      (∀ x ∈ G, MvPolynomial.eval (ICv.coord x) g = 0))
    (hred : ∀ N : Subgroup G, N.Normal → (∀ g ∈ N, (g.val.val - 1) ^ n = 0) → N = ⊥) :
    (∀ f g : MvPolynomial (ICv.Z (Fin n)) K₀,
      (∀ x ∈ G₀, MvPolynomial.eval (ICv.coord x) (f * g) = 0) →
      (∀ x ∈ G₀, MvPolynomial.eval (ICv.coord x) f = 0) ∨
      (∀ x ∈ G₀, MvPolynomial.eval (ICv.coord x) g = 0)) ∧
    (∀ N : Subgroup G₀, N.Normal → (∀ g ∈ N, (g.val.val - 1) ^ n = 0) → N = ⊥) := by
  classical
  have hG₀_cut : ∀ x, x ∈ G₀ ↔ SCCut.eqs S_fin (RingHom.id K₀) x := fun x =>
    (hG₀ x).trans (hS_iff K₀ (RingHom.id K₀) (ICv.coord x))
  have hG_cut : ∀ x, x ∈ G ↔ SCCut.eqs S_fin ι x := fun x =>
    (hG x).trans (hS_iff B ι (ICv.coord x))
  have hmap_mem : ∀ x ∈ G₀, ICv.mp ι x ∈ G := fun x hx =>
    (hG_cut _).mpr (SCCut.move S_fin (RingHom.id K₀) ι ι (by ext; rfl) x ((hG₀_cut x).mp hx))
  constructor
  · intro f g hfg
    have hfg_B : ∀ x ∈ G, MvPolynomial.eval (ICv.coord x)
        (MvPolynomial.map ι f * MvPolynomial.map ι g) = 0 := by
      intro x hx
      rw [← map_mul]
      have := SCCut.vup S_fin ι hG₀_cut hG_cut (f * g) hfg x hx
      rwa [SCCut.value, ← MvPolynomial.eval_map] at this
    rcases hirr (MvPolynomial.map ι f) (MvPolynomial.map ι g) hfg_B with hf | hg
    · left; intro x hx
      have := hf (ICv.mp ι x) (hmap_mem x hx)
      rw [← SCCut.peval ι x f] at this
      exact (map_eq_zero_iff ι ι.injective).mp this
    · right; intro x hx
      have := hg (ICv.mp ι x) (hmap_mem x hx)
      rw [← SCCut.peval ι x g] at this
      exact (map_eq_zero_iff ι ι.injective).mp this
  · intro N hN hNu
    let vanN : Ideal (MvPolynomial (ICv.Z (Fin n)) K₀) :=
      { carrier := {p | ∀ x ∈ N, MvPolynomial.eval (ICv.coord x.val) p = 0}, add_mem' := fun ha hb x hx => by simp [ha x hx, hb x hx]
        zero_mem' := fun _ _ => by simp
        smul_mem' := fun r a ha x hx => by simp [ha x hx] }
    let vanG : Ideal (MvPolynomial (ICv.Z (Fin n)) K₀) :=
      { carrier := {p | ∀ x ∈ G₀, MvPolynomial.eval (ICv.coord x) p = 0}, add_mem' := fun ha hb x hx => by simp [ha x hx, hb x hx]
        zero_mem' := fun _ _ => by simp
        smul_mem' := fun r a ha x hx => by simp [ha x hx] }
    -- Elementary product vanishing: if `F(X, Y)` vanishes on `A × Bset ⊆ K₀^Z × K₀^Z`, then `F`
    -- vanishes at any `(x, y) ∈ B^Z × B^Z` lying in `V(van A) × V(van Bset)`.
    have hprod_van : ∀ (A Bset : Set (ICv.Z (Fin n) → K₀))
        (x y : ICv.Z (Fin n) → B),
        (∀ p : MvPolynomial (ICv.Z (Fin n)) K₀,
          (∀ a ∈ A, MvPolynomial.eval a p = 0) → MvPolynomial.eval₂ ι x p = 0) →
        (∀ q : MvPolynomial (ICv.Z (Fin n)) K₀,
          (∀ b ∈ Bset, MvPolynomial.eval b q = 0) → MvPolynomial.eval₂ ι y q = 0) →
        ∀ (F : MvPolynomial (ICv.Z (Fin n) ⊕ ICv.Z (Fin n)) K₀),
          (∀ a ∈ A, ∀ b ∈ Bset, MvPolynomial.eval (Sum.elim a b) F = 0) →
          MvPolynomial.eval₂ ι (Sum.elim x y) F = 0 := by
      intro A Bset x y hx hy F hF
      let IA : Ideal (MvPolynomial (ICv.Z (Fin n)) K₀) :=
        { carrier := {p | ∀ a ∈ A, MvPolynomial.eval a p = 0}, add_mem' := fun ha hb a haA => by simp [ha a haA, hb a haA]
          zero_mem' := fun _ _ => by simp
          smul_mem' := fun r p hp a haA => by simp [hp a haA] }
      let QA := MvPolynomial (ICv.Z (Fin n)) K₀ ⧸ IA
      let BA := Module.Basis.ofVectorSpace K₀ QA
      let rep : Module.Basis.ofVectorSpaceIndex K₀ QA → MvPolynomial (ICv.Z (Fin n)) K₀ :=
        fun α => Classical.choose (Ideal.Quotient.mk_surjective (BA α))
      have hrep : ∀ α, Ideal.Quotient.mk IA (rep α) = BA α :=
        fun α => Classical.choose_spec (Ideal.Quotient.mk_surjective (BA α))
      -- Decompose `F` modulo `IA(inl)` as a finite sum `∑ α ∈ S, inl (rep α) * inr (g α)`.
      let inlR : MvPolynomial (ICv.Z (Fin n)) K₀ →ₐ[K₀]
          MvPolynomial (ICv.Z (Fin n) ⊕ ICv.Z (Fin n)) K₀ :=
        MvPolynomial.rename Sum.inl
      let inrR : MvPolynomial (ICv.Z (Fin n)) K₀ →ₐ[K₀]
          MvPolynomial (ICv.Z (Fin n) ⊕ ICv.Z (Fin n)) K₀ :=
        MvPolynomial.rename Sum.inr
      let J_inl : Ideal (MvPolynomial (ICv.Z (Fin n) ⊕ ICv.Z (Fin n)) K₀) :=
        Ideal.map inlR.toRingHom IA
      have hdec : ∀ G : MvPolynomial (ICv.Z (Fin n) ⊕ ICv.Z (Fin n)) K₀,
          ∃ (g : Module.Basis.ofVectorSpaceIndex K₀ QA →₀ MvPolynomial (ICv.Z (Fin n)) K₀),
            G - g.sum (fun α q => inlR (rep α) * inrR q) ∈ J_inl := by
        intro G
        induction G using MvPolynomial.induction_on' with
        | add G₁ G₂ h₁ h₂ =>
          obtain ⟨g₁, hg₁⟩ := h₁; obtain ⟨g₂, hg₂⟩ := h₂
          refine ⟨g₁ + g₂, ?_⟩
          have hs : (g₁ + g₂).sum (fun α q => inlR (rep α) * inrR q) =
              g₁.sum (fun α q => inlR (rep α) * inrR q) +
              g₂.sum (fun α q => inlR (rep α) * inrR q) :=
            Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [map_add, mul_add])
          rw [hs, show G₁ + G₂ -
              ((g₁.sum fun α q => inlR (rep α) * inrR q) +
                (g₂.sum fun α q => inlR (rep α) * inrR q)) =
              (G₁ - g₁.sum fun α q => inlR (rep α) * inrR q) +
              (G₂ - g₂.sum fun α q => inlR (rep α) * inrR q) by abel]
          exact J_inl.add_mem hg₁ hg₂
        | monomial m r =>
          let m₁ : ICv.Z (Fin n) →₀ ℕ := m.comapDomain Sum.inl Sum.inl_injective.injOn
          let m₂ : ICv.Z (Fin n) →₀ ℕ := m.comapDomain Sum.inr Sum.inr_injective.injOn
          have hm_split : monomial m r =
              inlR (monomial m₁ r) * inrR (monomial m₂ 1) := by
            rw [rename_monomial, rename_monomial, monomial_mul_monomial, mul_one]
            refine congrArg (fun d => monomial d r) (Finsupp.ext fun z => ?_)
            cases z with
            | inl i =>
              change m (Sum.inl i) = (Finsupp.mapDomain Sum.inl m₁) (Sum.inl i) +
                (Finsupp.mapDomain Sum.inr m₂) (Sum.inl i)
              rw [Finsupp.mapDomain_apply_of_injective Sum.inl_injective m₁ i,
                Finsupp.mapDomain_notin_range m₂ (Sum.inl i) (by rintro ⟨j, h⟩; cases h), add_zero]
              rfl
            | inr j =>
              change m (Sum.inr j) = (Finsupp.mapDomain Sum.inl m₁) (Sum.inr j) +
                (Finsupp.mapDomain Sum.inr m₂) (Sum.inr j)
              rw [Finsupp.mapDomain_notin_range m₁ (Sum.inr j) (by rintro ⟨i, h⟩; cases h),
                Finsupp.mapDomain_apply_of_injective Sum.inr_injective m₂ j, zero_add]
              rfl
          let c := BA.repr (Ideal.Quotient.mk IA (monomial m₁ r))
          have hc_mem : monomial m₁ r - c.sum (fun α s => C s * rep α) ∈ IA := by
            rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
            have hsr := BA.linearCombination_repr (Ideal.Quotient.mk IA (monomial m₁ r))
            rw [Finsupp.linearCombination_apply] at hsr
            conv_lhs => rw [← hsr]
            rw [Finsupp.sum, Finsupp.sum, map_sum]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [← hrep α]
            change (c α) • Ideal.Quotient.mk IA (rep α) =
              Ideal.Quotient.mk IA (C (c α) * rep α)
            rw [← smul_eq_C_mul]
            exact (map_smul (Ideal.Quotient.mkₐ K₀ IA) (c α) (rep α)).symm
          let g := c.mapRange (fun s => monomial m₂ s) (by simp)
          refine ⟨g, ?_⟩
          have hg_eq : g.sum (fun α q => inlR (rep α) * inrR q) =
              inlR (c.sum fun α s => C s * rep α) * inrR (monomial m₂ 1) := by
            dsimp only [g]
            rw [Finsupp.sum_mapRange_index (by intro _; simp), Finsupp.sum, Finsupp.sum,
              map_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [map_mul, rename_C, show monomial m₂ (c α) = C (c α) * monomial m₂ 1 by
              simp [C_mul_monomial], map_mul, rename_C]
            ring
          rw [hm_split, hg_eq, ← sub_mul, ← map_sub]
          exact J_inl.mul_mem_right _ (Ideal.mem_map_of_mem inlR.toRingHom hc_mem)
      obtain ⟨g, hg⟩ := hdec F
      have hJ_kill : ∀ G ∈ J_inl, MvPolynomial.eval₂ ι (Sum.elim x y) G = 0 := fun G hG =>
        Submodule.span_induction
          (by
            rintro _ ⟨p, hp, rfl⟩
            change MvPolynomial.eval₂ ι (Sum.elim x y) (rename Sum.inl p) = 0
            rw [MvPolynomial.eval₂_rename]
            exact hx p hp)
          (by simp)
          (fun a b _ _ ha hb => by rw [MvPolynomial.eval₂_add, ha, hb, add_zero])
          (fun r a _ ha => by rw [smul_eq_mul, MvPolynomial.eval₂_mul, ha, mul_zero])
          hG
      have hJ_kill_K₀ : ∀ (a : ICv.Z (Fin n) → K₀) (b : ICv.Z (Fin n) → K₀),
          a ∈ A → ∀ G ∈ J_inl, MvPolynomial.eval (Sum.elim a b) G = 0 := fun a b haA G hG =>
        Submodule.span_induction
          (by
            rintro _ ⟨p, hp, rfl⟩
            change MvPolynomial.eval (Sum.elim a b) (rename Sum.inl p) = 0
            rw [MvPolynomial.eval_rename]
            exact hp a haA)
          (by simp)
          (fun u v _ _ hu hv => by rw [map_add, hu, hv, add_zero])
          (fun r u _ hu => by rw [smul_eq_mul, map_mul, hu, mul_zero])
          hG
      have hg_van : ∀ α, ∀ b ∈ Bset, MvPolynomial.eval b (g α) = 0 := by
        intro α b hbB
        let cb : Module.Basis.ofVectorSpaceIndex K₀ QA →₀ K₀ :=
          g.mapRange (fun q => MvPolynomial.eval b q) (by simp)
        have hlin : Finsupp.linearCombination K₀ BA cb = 0 := by
          rw [Finsupp.linearCombination_apply]
          dsimp only [cb]
          rw [Finsupp.sum_mapRange_index (by intro _; simp), Finsupp.sum]
          have hmem : g.sum (fun β q => C (MvPolynomial.eval b q) * rep β) ∈ IA := by
            intro a haA
            have h1 := hJ_kill_K₀ a b haA _ hg
            rw [map_sub, hF a haA b hbB, zero_sub, neg_eq_zero] at h1
            rw [Finsupp.sum, map_sum, ← h1, Finsupp.sum, map_sum]
            refine Finset.sum_congr rfl fun β _ => ?_
            rw [MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_mul,
              show inlR (rep β) = rename Sum.inl (rep β) from rfl,
              show inrR (g β) = rename Sum.inr (g β) from rfl,
              MvPolynomial.eval_rename, MvPolynomial.eval_rename, mul_comm]
            rfl
          rw [← Ideal.Quotient.eq_zero_iff_mem, Finsupp.sum, map_sum] at hmem
          rw [← hmem]
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [← hrep β]
          change (MvPolynomial.eval b (g β)) • Ideal.Quotient.mk IA (rep β) =
            Ideal.Quotient.mk IA (C (MvPolynomial.eval b (g β)) * rep β)
          rw [← smul_eq_C_mul]
          exact (map_smul (Ideal.Quotient.mkₐ K₀ IA) _ _).symm
        have hcb0 : cb = 0 := (linearIndependent_iff.mp BA.linearIndependent) cb hlin
        have := congrArg (fun d => d α) hcb0
        simpa [cb, Finsupp.mapRange_apply] using this
      have hsum_kill : MvPolynomial.eval₂ ι (Sum.elim x y)
          (g.sum fun α q => inlR (rep α) * inrR q) = 0 := by
        rw [Finsupp.sum, MvPolynomial.eval₂_sum]
        refine Finset.sum_eq_zero fun α _ => ?_
        rw [MvPolynomial.eval₂_mul,
          show MvPolynomial.eval₂ ι (Sum.elim x y) (inrR (g α)) =
            MvPolynomial.eval₂ ι y (g α) from by
              change MvPolynomial.eval₂ ι (Sum.elim x y) (rename Sum.inr (g α)) = _
              rw [MvPolynomial.eval₂_rename]; rfl,
          hy (g α) (hg_van α), mul_zero]
      have hdiff := hJ_kill _ hg
      rw [MvPolynomial.eval₂_sub, hsum_kill, sub_zero] at hdiff
      exact hdiff
    let U_set : Set (ICv.G (Fin n) B) := {y | y ∈ G ∧ ∀ p ∈ vanN, SCCut.value ι y p = 0}
    let mulPoly : MvPolynomial (ICv.Z (Fin n)) K₀ →ₐ[K₀]
        MvPolynomial (ICv.Z (Fin n) ⊕ ICv.Z (Fin n)) K₀ :=
      MvPolynomial.aeval fun z =>
        if z.1 then
          ∑ k : Fin n, X (Sum.inl (true, z.2.1, k)) * X (Sum.inr (true, k, z.2.2))
        else
          ∑ k : Fin n, X (Sum.inr (false, z.2.1, k)) * X (Sum.inl (false, k, z.2.2))
    let invPoly : MvPolynomial (ICv.Z (Fin n)) K₀ →ₐ[K₀]
        MvPolynomial (ICv.Z (Fin n)) K₀ :=
      MvPolynomial.aeval fun z => X (!z.1, z.2.1, z.2.2)
    have hmulPoly_ev : ∀ {R : Type} [CommRing R] (φ : K₀ →+* R)
        (a b : ICv.G (Fin n) R) (p : MvPolynomial (ICv.Z (Fin n)) K₀),
        MvPolynomial.eval₂ φ (Sum.elim (ICv.coord a) (ICv.coord b)) (mulPoly p) =
        MvPolynomial.eval₂ φ (ICv.coord (a * b)) p := by
      intro R _ φ a b p
      induction p using MvPolynomial.induction_on with
      | C r => simp [mulPoly]
      | add p₁ p₂ h₁ h₂ => rw [map_add mulPoly, MvPolynomial.eval₂_add, MvPolynomial.eval₂_add, h₁, h₂]
      | mul_X p z hp =>
        rw [map_mul mulPoly, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, hp]
        congr 1
        dsimp only [mulPoly]
        rw [aeval_X]
        rcases z with ⟨fl, i, j⟩
        cases fl <;>
          simp [ICv.coord, Matrix.mul_apply, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul]
    have hinvPoly_ev : ∀ {R : Type} [CommRing R] (φ : K₀ →+* R)
        (a : ICv.G (Fin n) R) (p : MvPolynomial (ICv.Z (Fin n)) K₀),
        MvPolynomial.eval₂ φ (ICv.coord a) (invPoly p) =
        MvPolynomial.eval₂ φ (ICv.coord a⁻¹) p := by
      intro R _ φ a p
      induction p using MvPolynomial.induction_on with
      | C r => simp [invPoly]
      | add p₁ p₂ h₁ h₂ => rw [map_add invPoly, MvPolynomial.eval₂_add, MvPolynomial.eval₂_add, h₁, h₂]
      | mul_X p z hp =>
        rw [map_mul invPoly, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, hp]
        congr 1
        dsimp only [invPoly]
        rw [aeval_X, MvPolynomial.eval₂_X, MvPolynomial.eval₂_X]
        rcases z with ⟨fl, i, j⟩
        cases fl <;> rfl
    have hU_one : (1 : ICv.G (Fin n) B) ∈ U_set :=
      ⟨G.one_mem, fun p hp => by
        have h1 : MvPolynomial.eval (ICv.coord (1 : ICv.G (Fin n) K₀)) p = 0 :=
          hp 1 N.one_mem
        have := congrArg ι h1
        rw [map_zero] at this
        have hpe := SCCut.peval ι (1 : ICv.G (Fin n) K₀) p
        rw [MvPolynomial.eval_map] at hpe
        rw [map_one] at hpe
        change MvPolynomial.eval₂ ι (ICv.coord (1 : ICv.G (Fin n) B)) p = 0
        exact hpe.symm.trans this⟩
    have hU_inv : ∀ y ∈ U_set, y⁻¹ ∈ U_set := fun y ⟨hyG, hyN⟩ =>
      ⟨G.inv_mem hyG, fun p hp => by
        have hpinv : invPoly p ∈ vanN := fun x hx => by
          have := hinvPoly_ev (RingHom.id K₀) x.val p
          exact this.trans (hp x⁻¹ (N.inv_mem hx))
        exact (hinvPoly_ev ι y p).symm.trans (hyN (invPoly p) hpinv)⟩
    have hU_mul : ∀ x ∈ U_set, ∀ y ∈ U_set, x * y ∈ U_set := fun x ⟨hxG, hxN⟩ y ⟨hyG, hyN⟩ =>
      ⟨G.mul_mem hxG hyG, fun p hp => by
        change MvPolynomial.eval₂ ι (ICv.coord (x * y)) p = 0
        rw [← hmulPoly_ev ι x y p]
        let N_pts : Set (ICv.Z (Fin n) → K₀) := {w | ∃ a ∈ N, ICv.coord a.val = w}
        refine hprod_van N_pts N_pts (ICv.coord x) (ICv.coord y)
          (fun q hq => hxN q fun a ha => hq _ ⟨a, ha, rfl⟩)
          (fun q hq => hyN q fun b hb => hq _ ⟨b, hb, rfl⟩)
          (mulPoly p) ?_
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
        exact (hmulPoly_ev (RingHom.id K₀) a.val b.val p).trans (hp (a * b) (N.mul_mem ha hb))⟩
    let U_B : Subgroup (ICv.G (Fin n) B) :=
      { carrier := U_set
        one_mem' := hU_one
        inv_mem' := fun hx => hU_inv _ hx
        mul_mem' := fun hx hy => hU_mul _ hx _ hy }
    let U_G : Subgroup G :=
      { carrier := {x | x.val ∈ U_B}
        one_mem' := hU_one
        inv_mem' := fun hx => hU_inv _ hx
        mul_mem' := fun hx hy => hU_mul _ hx _ hy }
    have hU_norm : U_G.Normal := by
      refine ⟨fun x hx g => ?_⟩
      change g.val * x.val * g.val⁻¹ ∈ U_set
      refine ⟨G.mul_mem (G.mul_mem g.2 hx.1) (G.inv_mem g.2), fun p hp => ?_⟩
      -- Expand `g * x * g⁻¹` as `mulPoly (mulPoly p)` evaluated at `(g, x, g⁻¹)` via two applications of `hprod_van`!
      let G_pts : Set (ICv.Z (Fin n) → K₀) := {w | ∃ a ∈ G₀, ICv.coord a = w}
      let N_pts : Set (ICv.Z (Fin n) → K₀) := {w | ∃ a ∈ N, ICv.coord a.val = w}
      have hg_van : ∀ q : MvPolynomial (ICv.Z (Fin n)) K₀,
          (∀ a ∈ G_pts, MvPolynomial.eval a q = 0) → MvPolynomial.eval₂ ι (ICv.coord g.val) q = 0 :=
        fun q hq => by
          have := SCCut.vup S_fin ι hG₀_cut hG_cut q (fun a ha => hq _ ⟨a, ha, rfl⟩) g.val g.2
          exact this
      let subC : MvPolynomial (ICv.Z (Fin n) ⊕ ICv.Z (Fin n)) K₀ →ₐ[K₀]
          MvPolynomial (ICv.Z (Fin n) ⊕ ICv.Z (Fin n)) K₀ :=
        MvPolynomial.aeval fun w => match w with
          | Sum.inl z =>
            if z.1 then
              ∑ k : Fin n, X (Sum.inl (true, z.2.1, k)) * X (Sum.inr (true, k, z.2.2))
            else
              ∑ k : Fin n, X (Sum.inr (false, z.2.1, k)) * X (Sum.inl (false, k, z.2.2))
          | Sum.inr z => X (Sum.inl (!z.1, z.2.1, z.2.2))
      have hconj_ev : ∀ {R : Type} [CommRing R] (φ : K₀ →+* R)
          (u v : ICv.G (Fin n) R) (q : MvPolynomial (ICv.Z (Fin n)) K₀),
          MvPolynomial.eval₂ φ (Sum.elim (ICv.coord u) (ICv.coord v)) (subC (mulPoly q)) =
          MvPolynomial.eval₂ φ (ICv.coord (u * v * u⁻¹)) q := by
        intro R _ φ u v q
        have heq_f : ∀ F : MvPolynomial (ICv.Z (Fin n) ⊕ ICv.Z (Fin n)) K₀,
            MvPolynomial.eval₂ φ (Sum.elim (ICv.coord u) (ICv.coord v)) (subC F) =
            MvPolynomial.eval₂ φ (Sum.elim (ICv.coord (u * v)) (ICv.coord u⁻¹)) F := by
          intro F
          induction F using MvPolynomial.induction_on with
          | C r => simp [subC]
          | add a b ha hb => rw [map_add subC, MvPolynomial.eval₂_add, MvPolynomial.eval₂_add, ha, hb]
          | mul_X a w ha =>
            rw [map_mul subC, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, ha]
            congr 1
            dsimp only [subC]
            rw [aeval_X]
            cases w with
            | inl z =>
              rcases z with ⟨fl, i, j⟩
              cases fl <;>
                simp [ICv.coord, Matrix.mul_apply, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul]
            | inr z =>
              rcases z with ⟨fl, i, j⟩
              cases fl <;> simp [ICv.coord]
        rw [heq_f, hmulPoly_ev]
      change MvPolynomial.eval₂ ι (ICv.coord (g.val * x.val * g.val⁻¹)) p = 0
      rw [← hconj_ev ι g.val x.val p]
      refine hprod_van G_pts N_pts (ICv.coord g.val) (ICv.coord x.val) hg_van
        (fun q hq => hx.2 q fun b hb => hq _ ⟨b, hb, rfl⟩) (subC (mulPoly p)) ?_
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      exact (hconj_ev (RingHom.id K₀) a b.val p).trans
        (hp ⟨a * b.val * a⁻¹, G₀.mul_mem (G₀.mul_mem ha b.2) (G₀.inv_mem ha)⟩ (hN.conj_mem b hb ⟨a, ha⟩))
    have hU_unip : ∀ x ∈ U_G, (x.val.val - 1) ^ n = 0 := by
      intro x hx
      ext i j
      let entryMat : Matrix (Fin n) (Fin n) (MvPolynomial (ICv.Z (Fin n)) K₀) :=
        (Matrix.of fun a b => X (true, a, b)) - 1
      let entPoly : MvPolynomial (ICv.Z (Fin n)) K₀ := (entryMat ^ n) i j
      have hev_mat : ∀ {R : Type} [CommRing R] (φ : K₀ →+* R) (u : ICv.G (Fin n) R),
          MvPolynomial.eval₂ φ (ICv.coord u) entPoly = ((u.val - 1) ^ n) i j := by
        intro R _ φ u
        let evM := (MvPolynomial.eval₂Hom φ (ICv.coord u)).mapMatrix (m := Fin n)
        have hhom : evM (entryMat ^ n) = (u.val - 1) ^ n := by
          rw [map_pow evM]
          congr 1; ext a b
          change MvPolynomial.eval₂ φ (ICv.coord u) (entryMat a b) = (u.val - 1) a b
          by_cases hab : a = b
          · subst hab; simp [entryMat, ICv.coord]
          · simp [entryMat, ICv.coord, hab]
        exact congrArg (fun M : Matrix (Fin n) (Fin n) R => M i j) hhom
      have hmem_v : entPoly ∈ vanN := fun y hy =>
        (hev_mat (RingHom.id K₀) y.val).trans (by rw [hNu y hy]; rfl)
      exact (hev_mat ι x.val).symm.trans (hx.2 entPoly hmem_v)
    have hU_bot : U_G = ⊥ := hred U_G hU_norm hU_unip
    apply eq_bot_iff.mpr
    intro x hx
    rw [Subgroup.mem_bot]
    have hxin : (⟨ICv.mp ι x.val, hmap_mem x.val x.2⟩ : G) ∈ U_G := by
      refine ⟨hmap_mem x.val x.2, fun p hp => ?_⟩
      change MvPolynomial.eval₂ ι (ICv.coord (ICv.mp ι x.val)) p = 0
      rw [show MvPolynomial.eval₂ ι (ICv.coord (ICv.mp ι x.val)) p =
        ι (MvPolynomial.eval (ICv.coord x.val) p) from by
          have h := SCCut.peval ι x.val p
          rw [MvPolynomial.eval_map] at h
          exact h.symm]
      rw [hp x hx, map_zero]
    rw [hU_bot, Subgroup.mem_bot] at hxin
    have hval1 : ICv.mp ι x.val = 1 := congrArg Subtype.val hxin
    apply Subtype.ext; apply Units.ext; ext i j
    exact ι.injective (by
      have := congrArg (fun g : ICv.G (Fin n) B => g.val i j) hval1
      simpa [ICv.mp, Matrix.one_apply] using this)

/-- Given a `LocalData` with residue cardinality `q = p ^ n₀`, for every finite set `F ⊆ k`
(where `k = AlgebraicClosure κ`) and every `d₀ > 0`, there is `d > 0` with `d₀ ∣ d` such that
every `z ∈ F` satisfies `z ^ (q ^ d) = z`. -/
lemma exists_mult_d_pow_eq {p n₀ : ℕ} [Fact p.Prime] {κ : Type} [Field κ] [CharP κ p]
    {k : Type} [Field k] [Algebra κ k] [CharP k p]
    (hκ_fin : Finite κ)
    (hcard_κ : Nat.card κ = p ^ n₀) (hn₀ : 0 < n₀)
    (d₀ : ℕ) (hd₀ : 0 < d₀)
    (F : Finset k)
    (hF_alg : ∀ z ∈ F, IsAlgebraic κ z) :
    ∃ d : ℕ, 0 < d ∧ d₀ ∣ d ∧ ∀ z ∈ F, z ^ (Nat.card κ ^ d) = z := by
  classical
  have hsingle : ∀ z ∈ F, ∃ m : ℕ, 0 < m ∧ z ^ (Nat.card κ ^ m) = z := by
    intro z hz
    have halg : IsAlgebraic κ z := hF_alg z hz
    haveI : Finite κ := hκ_fin
    let Lz := IntermediateField.adjoin κ ({z} : Set k)
    haveI : FiniteDimensional κ Lz :=
      IntermediateField.adjoin.finiteDimensional halg.isIntegral
    haveI : Finite Lz := Module.finite_of_finite κ
    letI : Fintype Lz := Fintype.ofFinite Lz
    let m := Module.finrank κ Lz
    have hm_pos : 0 < m := Module.finrank_pos
    have hcard_Lz : Fintype.card Lz = Nat.card κ ^ m := by
      letI : Fintype κ := Fintype.ofFinite κ
      have := Module.card_eq_pow_finrank (K := κ) (V := Lz)
      simpa [m, Nat.card_eq_fintype_card] using this
    let zL : Lz := ⟨z, IntermediateField.mem_adjoin_simple_self κ z⟩
    have hz_pow : zL ^ (Fintype.card Lz) = zL := FiniteField.pow_card zL
    rw [hcard_Lz] at hz_pow
    exact ⟨m, hm_pos, congrArg Subtype.val hz_pow⟩
  choose mf hmf using fun z (hz : z ∈ F) => hsingle z hz
  let d := d₀ * ∏ z ∈ F.attach, mf z.1 z.2
  have hd_pos : 0 < d :=
    Nat.mul_pos hd₀ (Finset.prod_pos fun z _ => (hmf z.1 z.2).1)
  refine ⟨d, hd_pos, dvd_mul_right d₀ _, fun z hz => ?_⟩
  have hdvd : mf z hz ∣ d :=
    dvd_trans (Finset.dvd_prod_of_mem (fun w : {x // x ∈ F} => mf w.1 w.2)
      (Finset.mem_attach F ⟨z, hz⟩)) (dvd_mul_left _ d₀)
  obtain ⟨t, ht⟩ := hdvd
  rw [ht, pow_mul]
  have h1 := (hmf z hz).2
  have hiter : ∀ (a : ℕ), z ^ a = z → ∀ k : ℕ, z ^ a ^ k = z := fun a ha k => by
    induction k with
    | zero => rw [pow_zero, pow_one]
    | succ k ih => rw [pow_succ, pow_mul, ih, ha]
  exact hiter (Nat.card κ ^ mf z hz) h1 t

end
end V4UMPA
