import Mathlib

theorem Conjectures.Liuxiv.V1StratifiedCharpolyMobius : (∀ (P k V : Type) [PartialOrder P] [DecidableEq P] [Fintype P] [LocallyFiniteOrder P]
  [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  (F : P → Submodule k V) (T : V →ₗ[k] V),
  Monotone F →
  (∀ (x : P) (s : Finset P), (∀ y ∈ s, ¬ x ≤ y) →
    F x ⊓ (⨆ y ∈ s, F y) ≤ ⨆ z < x, F z) →
  let L := fun x => (⨆ z < x, F z).comap (F x).subtype
  ∀ (A : ∀ x, (F x) →ₗ[k] (F x))
    (B : ∀ x, ((F x) ⧸ L x) →ₗ[k] ((F x) ⧸ L x)),
    (∀ x (v : F x), (A x v : V) = T v) →
    (∀ x (v : F x), B x ((L x).mkQ v) = (L x).mkQ (A x v)) →
    (∀ (s : Finset P), IsLowerSet (↑s : Set P) →
      let W := ⨆ y ∈ s, F y
      ∀ C : W →ₗ[k] W, (∀ v : W, (C v : V) = T v) →
        C.charpoly = ∏ y ∈ s, (B y).charpoly) ∧
    ∀ x : P, let μ := fun y => IncidenceAlgebra.mu ℤ y x
      (B x).charpoly * (∏ y : P, (A y).charpoly ^ (-μ y).toNat) =
        ∏ y : P, (A y).charpoly ^ (μ y).toNat) := by
  set_option maxHeartbeats 3000000 in
  (classical
  intro P K V _ _ _ _ _ _ _ _ F T hm ha L A B hA hB
  have dec {L M N : Type} [AddCommGroup L] [AddCommGroup M] [AddCommGroup N]
      [Module K L] [Module K M] [Module K N] [FiniteDimensional K L]
      [FiniteDimensional K M] [FiniteDimensional K N] (f : L →ₗ[K] M) (g : M →ₗ[K] N)
      (x : Module.End K L) (y : Module.End K M) (z : Module.End K N)
      (ex : Function.Exact f g) (hf : Function.Injective f)
      (hg : LinearMap.range g = ⊤)
      (hx : ∀ p, y (f p) = f (x p)) (hy : ∀ p, z (g p) = g (y p)) :
      y.charpoly = x.charpoly * z.charpoly ∧
      LinearMap.trace K M y = LinearMap.trace K L x + LinearMap.trace K N z := by
    obtain ⟨s,hs⟩ := g.exists_rightInverse_of_surjective hg
    obtain ⟨e,ef,eg⟩ := ex.splitSurjectiveEquiv hf ⟨s,hs⟩
    have e1 (p) : e.symm (p,0) = f p := (LinearMap.congr_fun ef p).symm
    have e2 (p) : (e p).2 = g p := (LinearMap.congr_fun eg p).symm
    have e3 (p) : e.conj y (p,0) = (x p,0) := by
      change e (y (e.symm (p,0))) = _
      rw [e1,hx,← e1,e.apply_symm_apply]
    have e4 (p : L × N) : (e.conj y p).2 = z p.2 := by
      change (e (y (e.symm p))).2 = _
      rw [e2,← hy,← e2,e.apply_symm_apply]
    let bl := Module.finBasis K L
    let bn := Module.finBasis K N
    let t := bl.prod bn
    let H := LinearMap.toMatrix t t (e.conj y)
    let R := H.submatrix Sum.inl Sum.inr
    have q : LinearMap.toMatrix t t (e.conj y) = Matrix.fromBlocks (LinearMap.toMatrix bl bl x) R 0
        (LinearMap.toMatrix bn bn z) := by
      ext (i|i) (j|j)
      · simp [H,t,LinearMap.toMatrix_apply,e3]
      · rfl
      · simp [H,t,LinearMap.toMatrix_apply,e3]
      · simp [t,LinearMap.toMatrix_apply]
        rw [show (e (y (e.symm (0, bn j)))).2 = z (bn j) from e4 (0, bn j)]
    constructor
    · rw [← e.charpoly_conj y,← LinearMap.charpoly_toMatrix _ t,q,
        Matrix.charpoly_fromBlocks_zero₂₁,LinearMap.charpoly_toMatrix,LinearMap.charpoly_toMatrix]
    · rw [← LinearMap.trace_conj' y e,LinearMap.trace_eq_matrix_trace K t,q,
        LinearMap.trace_eq_matrix_trace K bl,LinearMap.trace_eq_matrix_trace K bn]
      simp [Matrix.trace,Fintype.sum_sum_type]
  let W (s : Finset P) := ⨆ y ∈ s, F y
  have incl (s : Finset P) (y : P) (hy : y ∈ s) : F y ≤ W s := le_iSup₂_of_le y hy le_rfl
  have inv (s : Finset P) : W s ≤ (W s).comap T := by
    refine iSup₂_le fun y hy v hv => ?_
    change T v ∈ W s
    rw [← show (A y ⟨v,hv⟩ : V) = T v from hA y _]
    exact incl s y hy (A y ⟨v,hv⟩).property
  have fact (s : Finset P) (hs : IsLowerSet (↑s : Set P)) (C : W s →ₗ[K] W s)
      (hc : ∀ v : W s, (C v : V) = T v) : C.charpoly = ∏ y ∈ s, (B y).charpoly := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      by_cases ne : s.Nonempty
      case neg =>
        have bot : W s = ⊥ := by simp [W, Finset.not_nonempty_iff_eq_empty.mp ne]
        have z : C = 0 := by
          ext v
          have h := (C v).property
          have h := bot.le h
          simp at h
          rw [h];rfl
        rw [z, LinearMap.charpoly_zero]
        have rk : Module.finrank K (W s) = 0 := by rw [bot];simp
        simp [rk, Finset.not_nonempty_iff_eq_empty.mp ne]
      obtain ⟨x,hx,hmax⟩ := Finset.exists_maximal ne
      let t := s.erase x
      have lo : IsLowerSet (↑t : Set P) := by
        intro a b hab hb
        obtain ⟨ha,hs'⟩ := Finset.mem_erase.mp hb
        exact Finset.mem_erase.mpr ⟨fun he => ha (le_antisymm (hmax hs' (he ▸ hab)) (he ▸ hab)), hs hab hs'⟩
      let D : Module.End K (W t) := T.restrict (p := W t) (fun _ h => inv t h)
      have hd : D.charpoly = ∏ y ∈ t, (B y).charpoly := ih t (Finset.erase_ssubset hx) lo D (fun _ => rfl)
      have no (y) (hy : y ∈ t) : ¬x ≤ y := fun he =>
        (Finset.mem_erase.mp hy).1 (le_antisymm (hmax (Finset.mem_erase.mp hy).2 he) he)
      have low : (⨆ z < x, F z) ≤ W t :=
        iSup₂_le fun z hz => incl t z (Finset.mem_erase.mpr ⟨hz.ne, hs hz.le hx⟩)
      have inter (v : F x) : v ∈ L x ↔ (v : V) ∈ W t :=
        ⟨fun h => low h,fun h => ha x t no (show (v:V) ∈ F x ⊓ W t from ⟨v.property,h⟩)⟩
      have interA (v : F x) (h : v ∈ L x) : A x v ∈ L x := by
        rw [inter, hA]; exact inv t ((inter v).mp h)
      let E : Module.End K (L x) := (A x).restrict interA
      have fx := dec (L x).subtype (L x).mkQ E (A x) (B x)
        (by rw [LinearMap.exact_iff, Submodule.ker_mkQ, Submodule.range_subtype])
        (L x).subtype_injective (LinearMap.range_eq_top.mpr (L x).mkQ_surjective) (fun _ => rfl) (hB x)
      have wt : W t ≤ W s := iSup₂_le fun y hy => incl s y (Finset.mem_erase.mp hy).2
      have ws : W s = F x ⊔ W t := by
        refine le_antisymm (iSup₂_le fun y hy => ?_) (sup_le (incl s x hx) wt)
        by_cases e : y = x
        · rw [e]; exact le_sup_left
        exact le_sup_of_le_right (incl t y (Finset.mem_erase.mpr ⟨e,hy⟩))
      let l : L x →ₗ[K] W t := ((F x).subtype.comp (L x).subtype).codRestrict _ (fun v => (inter _).mp v.property)
      let f := (L x).subtype.prod (-l)
      let g := (Submodule.inclusion (incl s x hx)).coprod (Submodule.inclusion wt)
      have gv (v : F x × W t) : (g v : V) = (v.1 : V) + (v.2 : V) := rfl
      have ex : Function.Exact f g := by
        rintro ⟨v,w⟩
        constructor
        · intro h
          have h' : (v : V) + (w : V) = 0 := congrArg Subtype.val h
          have h'' : (v : V) = -(w : V) := eq_neg_of_add_eq_zero_left h'
          refine ⟨⟨v,(inter v).mpr (by rw [h'']; exact (W t).neg_mem w.property)⟩, Prod.ext rfl ?_⟩
          apply Subtype.ext
          change -(v : V) = (w : V)
          rw [h'',neg_neg]
        · rintro ⟨a,h⟩
          rw [← h]
          apply Subtype.ext
          exact add_neg_cancel _
      have surj : LinearMap.range g = ⊤ := by
        apply LinearMap.range_eq_top.mpr
        intro v
        have hv := v.property
        have hv := Submodule.mem_sup.mp (ws.le hv)
        obtain ⟨a,ha,b,hb,eq⟩ := hv
        exact ⟨(⟨a,ha⟩,⟨b,hb⟩),Subtype.ext eq⟩
      have h1 : ∀ v, ((A x).prodMap D) (f v) = f (E v) := by
        intro v
        refine Prod.ext rfl (Subtype.ext ?_)
        change T (-(v.val.val)) = -((A x v.val : V))
        rw [map_neg,hA]
      have h2 : ∀ v, C (g v) = g (((A x).prodMap D) v) := by
        intro v; apply Subtype.ext
        rw [hc,gv,gv,map_add]
        exact congrArg (· + T v.2) (hA x v.1).symm
      have hy := (dec f g E ((A x).prodMap D) C ex
        (fun _ _ h => Subtype.ext (congrArg Prod.fst h)) surj h1 h2).1
      rw [LinearMap.charpoly_prodMap, fx.1, mul_assoc, hd] at hy
      rw [← Finset.mul_prod_erase s (fun y => (B y).charpoly) hx]
      exact (mul_left_cancel₀ E.charpoly_monic.ne_zero hy).symm
  refine ⟨fact, ?_⟩
  intro x μ
  have pa (y : P) : (A y).charpoly = ∏ z : P, if z ≤ y then (B z).charpoly else 1 := by
    let s := Finset.univ.filter fun z => z ≤ y
    have ms (z) : z ∈ s ↔ z ≤ y := by simp [s]
    have w : W s = F y := le_antisymm (iSup₂_le fun z hz => hm ((ms z).mp hz))
      (incl s y ((ms y).mpr le_rfl))
    rw [← Finset.prod_filter]
    have f := fact s (by
      intro a b hab hb
      exact (ms b).mpr (hab.trans ((ms a).mp hb)))
    have ff (D : Submodule K V) (e : W s = D) (Z : Module.End K D) (hz : ∀ v : D, (Z v : V) = T v) :
        Z.charpoly = ∏ i ∈ s, (B i).charpoly := by subst D; exact f Z hz
    exact ff _ w (A y) (hA y)
  have pp (d : P → ℕ) :
      (∏ y, (A y).charpoly ^ d y) = ∏ z, (B z).charpoly ^ (∑ y : P, if z ≤ y then d y else 0) := by
    simp_rw [pa,← Finset.prod_pow]
    rw [Finset.prod_comm]
    apply Finset.prod_congr rfl
    intro z _
    rw [← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_congr rfl
    intro y _
    split <;> simp
  rw [pp (fun y => (-μ y).toNat), pp (fun y => (μ y).toNat)]
  have ee : (B x).charpoly = ∏ z : P, if z = x then (B z).charpoly else 1 := by simp
  conv => lhs; lhs; rw [ee]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro z _
  have sum : (∑ y : P, if z ≤ y then μ y else 0) = if z = x then 1 else 0 := by
    rw [← Finset.sum_filter]
    refine Eq.trans ?_ (IncidenceAlgebra.sum_Icc_mu_left (𝕜 := ℤ) z x)
    symm
    refine Finset.sum_subset (fun y hy => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(Finset.mem_Icc.mp hy).1⟩) ?_
    intro y h h'
    exact IncidenceAlgebra.apply_eq_zero_of_not_le
      (fun hy => h' (Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp h).2,hy⟩)) _
  have rel : (∑ y : P, if z ≤ y then (μ y).toNat else 0) =
      (if z = x then 1 else 0) + ∑ y : P, if z ≤ y then (-μ y).toNat else 0 := by
    zify
    push_cast
    rw [← sub_eq_iff_eq_add,← Finset.sum_sub_distrib]
    refine Eq.trans ?_ sum
    apply Finset.sum_congr rfl
    intro y _
    split <;> omega
  rw [rel,pow_add]
  by_cases e : z = x <;> simp [e])
