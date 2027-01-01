import Mathlib

set_option maxHeartbeats 1200000 in
lemma cover424 : (by
  classical
  exact
    ∀ (G I : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Fintype I]
      (Γ K : Subgroup G) (B : Finset G)
      (n : I → ℕ) (a : ∀ i, Fin (n i) → G) (w : ∀ i, Fin (n i) → ℂ) (c : I → ℂ),
    let same := fun x y : G => ∃ γ ∈ Γ, ∃ k ∈ K, x = γ*y*k
    let small := fun x : G => ∃ b ∈ B, same x b
    let base := fun f : G → ℂ => ∀ x y, same x y → f x = f y
    let act := fun (i : I) (f : G → ℂ) (x : G) => ∑ j, w i j * f (x * a i j)
    let eig := fun f : G → ℂ => base f ∧ (∀ x, f x ≠ 0 → small x) ∧
      ∀ i x, act i f x = c i * f x
    let near := fun x : G => small x ∨ ∃ i j, ∃ k ∈ K, small (x * k * a i j)
    let cover := fun R : Finset G => (∀ r ∈ R, near r) ∧ (∀ x, near x ↔ ∃! r : ↥R, same x r.val)
    let atom := fun (b : ↥B) (x : G) => if same x b.val then (1 : ℂ) else 0
    let liftFn := fun (v : ↥B → ℂ) (x : G) => ∑ b, v b * atom b x
    IsOpen (K : Set G) → IsCompact (K : Set G) →
    (∀ b ∈ B, ∀ d ∈ B, same b d → b = d) →
    (∀ i f, base f → base (act i f)) →
    (∃ R, cover R) ∧
    (∀ v, base (liftFn v)) ∧ (∀ v (b : ↥B), liftFn v b.val = v b) ∧
    (∀ f, base f → (∀ x, f x ≠ 0 → small x) → f = liftFn (fun b => f b.val)) ∧
    (∀ x y, same x y → same y x)) := by
  classical
  intro G I _ _ _ _ Γ K B n a w c same small base act eig near cover atom liftFn ho hc hb _
  have refl (x : G) : same x x := ⟨1,Γ.one_mem,1,K.one_mem,by simp⟩
  have symm : ∀ x y, same x y → same y x := by
    rintro x y ⟨g,hg,k,hk,rfl⟩
    exact ⟨g⁻¹,Γ.inv_mem hg,k⁻¹,K.inv_mem hk,by group⟩
  have trans {x y z} : same x y → same y z → same x z := by
    rintro ⟨g,hg,k,hk,rfl⟩ ⟨f,hf,l,hl,rfl⟩
    exact ⟨g*f,Γ.mul_mem hg hf,l*k,K.mul_mem hl hk,by group⟩
  have hn {x y} (h : same x y) : near y → near x := by
    rintro (⟨b,hb,e⟩|⟨i,j,l,hl,b,hb,e⟩)
    · exact .inl ⟨b,hb,trans h e⟩
    obtain ⟨g,hg,k,hk,rfl⟩ := h
    exact .inr ⟨i,j,k⁻¹*l,K.mul_mem (K.inv_mem hk) hl,b,hb,
      trans ⟨g,hg,1,K.one_mem,by group⟩ e⟩
  have hbase (v : ↥B → ℂ) : base (liftFn v) := by
    intro x y h
    refine Finset.sum_congr rfl fun b _ => ?_
    have e : same x b.val ↔ same y b.val := ⟨trans (symm _ _ h),trans h⟩
    simp only [atom,e]
  have hv (v : ↥B → ℂ) (b : ↥B) : liftFn v b.val = v b := by
    unfold liftFn
    rw [Finset.sum_eq_single b]
    · simp [atom,refl]
    · intro d _ hd
      have h : ¬same b.val d.val :=
        fun h => hd (Subtype.ext (hb _ b.property _ d.property h).symm)
      simp [atom,h]
    · simp
  refine ⟨?_,hbase,hv,?_,symm⟩
  · let S : Setoid G := ⟨same,⟨refl,fun h => symm _ _ h,fun h h' => trans h h'⟩⟩
    let p (x : G) := (Quotient.mk S x).out
    have hp (x : G) : same (p x) x := Quotient.mk_out (s:=S) x
    have he {x y : G} (h : same x y) : p x = p y :=
      congrArg Quotient.out (Quotient.sound (s:=S) h)
    let D : Set G := (B : Set G) ∪ ⋃ i : I, ⋃ j : Fin (n i), ⋃ b : ↥B,
      (fun k : G => b.val * k * (a i j)⁻¹) '' (K : Set G)
    have hD : IsCompact D := B.finite_toSet.isCompact.union
      (isCompact_iUnion fun i => isCompact_iUnion fun j => isCompact_iUnion fun b =>
        hc.image ((continuous_const.mul continuous_id).mul continuous_const))
    have mapD (x : G) (hx : near x) : ∃ y ∈ D, same x y := by
      rcases hx with ⟨b,hb,e⟩|⟨i,j,k,hk,b,hb,g,hg,l,hl,e⟩
      · exact ⟨b,.inl hb,e⟩
      refine ⟨b*l*(a i j)⁻¹,.inr (Set.mem_iUnion₂.mpr ⟨i,j,Set.mem_iUnion.mpr
        ⟨⟨b,hb⟩,l,hl,rfl⟩⟩),g,hg,k⁻¹,K.inv_mem hk,?_⟩
      calc
        x = (x*k*a i j)*(a i j)⁻¹*k⁻¹ := by group
        _ = _ := by rw [e]; group
    let T (x : G) : Set G := {y | x⁻¹*y ∈ K}
    have hT (x) : IsOpen (T x) := ho.preimage (continuous_const.mul continuous_id)
    obtain ⟨s,hs⟩ := hD.elim_finite_subcover T hT
      (fun x _ => Set.mem_iUnion.mpr ⟨x,show x⁻¹*x ∈ K by simp⟩)
    let R := (s.image p).filter near
    have hr (r : ↥R) : near r.val := (Finset.mem_filter.mp r.property).2
    have hpr (r : ↥R) : p r.val = r.val := by
      obtain ⟨x,_,hx⟩ := Finset.mem_image.mp (Finset.mem_filter.mp r.property).1
      rw [← hx]
      exact he (hp x)
    refine ⟨R,fun x hx => hr ⟨x,hx⟩,fun x => ⟨?_,?_⟩⟩
    · intro hx
      obtain ⟨y,hy,e⟩ := mapD x hx
      obtain ⟨z,hz,hzy⟩ := Set.mem_iUnion₂.mp (hs hy)
      have ex : same x (p z) := trans e (trans ⟨1,Γ.one_mem,z⁻¹*y,hzy,by group⟩ (symm _ _ (hp z)))
      refine ⟨⟨p z,Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hz,hn (symm _ _ ex) hx⟩⟩,
        ex,fun r er => Subtype.ext ?_⟩
      exact (hpr r).symm.trans ((he er).symm.trans ((he ex).trans (he (hp z))))
    · rintro ⟨r,er,_⟩
      exact hn er (hr r)
  · intro f hf hsmall
    funext x
    by_cases h : small x
    · obtain ⟨b,hb,e⟩ := h
      rw [hf _ _ e,hbase (fun d => f d.val) _ _ e]
      exact (hv (fun d => f d.val) ⟨b,hb⟩).symm
    have hx : f x = 0 := Classical.byContradiction fun h' => h (hsmall x h')
    rw [hx]
    symm
    exact Finset.sum_eq_zero fun d _ => by
      have hd : ¬same x d.val := fun e => h ⟨_,d.property,e⟩
      simp [atom,hd]

open scoped InnerProductSpace in
lemma ex424 {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    (D : Matrix Y X ℂ) (n : ℕ) :
    let M := D.conjTranspose * D
    let t := fun j : ℕ => Matrix.trace (M ^ j)
    ∃ u : Fin n → ℂ, ∀ j : Fin n,
      t (j.val + 1) = ∑ i, u i * t (j.val + 1 + (i.val + 1)) := by
  classical
  intro M t
  let V (a : ℕ) : EuclideanSpace ℂ (X × X) :=
    WithLp.toLp 2 (fun z => (M ^ a) z.2 z.1)
  have h (a b : ℕ) : ⟪V a,V b⟫_ℂ = t (a+b) := by
    have hm : (M^a).conjTranspose = M^a := (Matrix.isHermitian_conjTranspose_mul_self D).pow a
    change _ = Matrix.trace (M^(a+b))
    rw [pow_add, ← hm, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Fintype.sum_prod_type, V, Pi.star_apply,
      Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,mul_comm]
  let f (i : Fin n) := V (i.val+1)
  let S := Submodule.span ℂ (Set.range f)
  have hm : S.starProjection (V 0) ∈ S := (S.orthogonalProjectionOnto (V 0)).property
  obtain ⟨u,hu⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ (v:=f)).mp hm
  refine ⟨u,fun j => ?_⟩
  have e := (S.mem_orthogonal _).mp (Submodule.sub_starProjection_mem_orthogonal (K:=S) (V 0))
    (f j) (Submodule.subset_span (Set.mem_range_self j))
  rw [inner_sub_right,← hu,inner_sum,sub_eq_zero] at e
  simpa only [inner_smul_right,f,h,add_zero] using e

open scoped ComplexOrder in
set_option maxHeartbeats 800000 in
lemma solve424 {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    (D : Matrix Y X ℂ) (n : ℕ) (hn : Fintype.card X = n) :
    let M := D.conjTranspose * D
    let t := fun j : ℕ => Matrix.trace (M ^ j)
    let solve := fun u : Fin n → ℂ => ∀ j : Fin n,
      t (j.val + 1) = ∑ i, u i * t (j.val + 1 + (i.val + 1))
    let proj := fun u : Fin n → ℂ =>
      (1 : Matrix X X ℂ) - ∑ i, u i • M ^ (i.val + 1)
    ∀ u, solve u → let P := proj u; M * P = 0 := by
  intro M t solve proj u hu P
  have H : M.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self D
  let L : Matrix X X ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun A => Matrix.trace (A * M * P)
      map_add' := by intro A B; simp only [Matrix.add_mul,Matrix.trace_add]
      map_smul' := by intro c A; simp only [Matrix.smul_mul,Matrix.trace_smul,RingHom.id_apply] }
  have hs (j : ℕ) (hj : j < n) : L (M^j) = 0 := by
    change Matrix.trace (M^j * M * proj u) = 0
    rw [← pow_succ]
    unfold proj
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_sum, Matrix.trace_sub, Matrix.trace_sum]
    apply sub_eq_zero.mpr
    refine (hu ⟨j,hj⟩).trans ?_
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.mul_smul,← pow_add, Matrix.trace_smul]
    rfl
  have he (j : ℕ) (hj : j ≤ n) : L (M^j) = 0 := by
    rcases hj.eq_or_lt with rfl|hlt
    · have hdeg : M.charpoly.natDegree = j := M.charpoly_natDegree_eq_dim.trans hn
      have hlead := M.charpoly_monic.coeff_natDegree
      rw [hdeg] at hlead
      have h := M.aeval_self_charpoly
      rw [Polynomial.aeval_eq_sum_range, hdeg, Finset.sum_range_succ, hlead, one_smul] at h
      have hh := congrArg L h
      rw [map_add,map_sum,map_zero] at hh
      have hsum : (∑ i ∈ Finset.range j, L (M.charpoly.coeff i • M^i)) = 0 := by
        exact Finset.sum_eq_zero fun i hi => by rw [map_smul,hs _ (Finset.mem_range.mp hi),smul_zero]
      rwa [hsum,zero_add] at hh
    exact hs _ hlt
  have hp : L P.conjTranspose = 0 := by
    have h1 := he 0 (Nat.zero_le _)
    rw [pow_zero] at h1
    unfold P proj
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_sum, map_sub, map_sum,h1]
    rw [Finset.sum_eq_zero, sub_zero]
    intro i _
    rw [Matrix.conjTranspose_smul, (H.pow _).eq, map_smul, he _ i.isLt,smul_zero]
  have hD : D * P = 0 := by
    apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc D.conjTranspose, ← Matrix.mul_assoc]
    exact hp
  change D.conjTranspose * D * P = 0
  rw [Matrix.mul_assoc,hD,Matrix.mul_zero]

open Matrix in
open scoped ComplexOrder in
lemma proj424 {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    (D : Matrix Y X ℂ) (n : ℕ) (hn : Fintype.card X = n) :
    let M := D.conjTranspose * D
    let t := fun j : ℕ => Matrix.trace (M ^ j)
    let proj := fun u : Fin n → ℂ =>
      (1 : Matrix X X ℂ) - ∑ i, u i • M ^ (i.val + 1)
    ∀ u, let P := proj u
         let mass := (n : ℂ) - ∑ i, u i * t (i.val + 1)
         M * P = 0 → P * P = P ∧ P.conjTranspose = P ∧
           (∀ v, D.mulVec v = 0 ↔ P.mulVec v = v) ∧ mass = (P.rank : ℂ) ∧
           (mass ≠ 0 ↔ P ≠ 0) ∧ (mass ≠ 0 → ∃ b, P b b ≠ 0) := by
  intro M t proj u P mass h
  have hp : P * P = P := by
    change (1 - ∑ i, u i • M ^ (i.val+1)) * P = P
    rw [sub_mul, one_mul, Finset.sum_mul]
    simp [pow_succ, Matrix.mul_assoc, h]
  have hm : M.conjTranspose = M := by simp [M]
  have hc : P.conjTranspose * M = 0 := by
    simpa only [conjTranspose_mul, hm, conjTranspose_zero] using congrArg Matrix.conjTranspose h
  have hpp : P.conjTranspose * P = P.conjTranspose := by
    change P.conjTranspose * (1 - ∑ i, u i • M ^ (i.val+1)) = P.conjTranspose
    rw [mul_sub, mul_one, Finset.mul_sum]
    simp [pow_succ', ← Matrix.mul_assoc, hc]
  have hs : P.conjTranspose = P := by
    have h1 := congrArg Matrix.conjTranspose hpp
    rw [conjTranspose_mul, conjTranspose_conjTranspose] at h1
    exact hpp.symm.trans h1
  have hk (v : X → ℂ) : D.mulVec v = 0 ↔ P.mulVec v = v := by
    rw [← Matrix.conjTranspose_mul_self_mulVec_eq_zero]
    change M.mulVec v = 0 ↔ _
    constructor
    · intro hv
      change (1 - ∑ i, u i • M ^ (i.val+1)).mulVec v = v
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.sum_mulVec]
      simp [Matrix.smul_mulVec, pow_succ, ← Matrix.mulVec_mulVec, hv]
    · intro hv
      calc
        M.mulVec v = M.mulVec (P.mulVec v) := congrArg M.mulVec hv.symm
        _ = 0 := by rw [Matrix.mulVec_mulVec, h, Matrix.zero_mulVec]
  have ht : mass = P.trace := by
    simp only [P,proj,trace_sub,trace_one,hn,trace_sum,trace_smul,smul_eq_mul,mass,t]
  have hd : IsIdempotentElem P.toLin' := by
    change P.toLin' ∘ₗ P.toLin' = P.toLin'
    rw [← Matrix.toLin'_mul,hp]
  refine ⟨hp,hs,hk,?_,?_,?_⟩
  · rw [ht, ← Matrix.trace_toLin'_eq]
    exact (LinearMap.IsIdempotentElem.isProj_range _ hd).trace
  · rw [ht, ← Matrix.trace_toLin'_eq, ne_eq, LinearMap.IsIdempotentElem.trace_eq_zero_iff hd]
    simp
  · intro hx
    by_contra! hzero
    exact hx (ht.trans (Finset.sum_eq_zero (fun i _ => hzero i)))

set_option maxHeartbeats 1600000 in

theorem Conjectures.LanglandsBridges.V4TraceSphericalDefectMoments : (by
  classical
  exact
    ∀ (G I : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Fintype I]
      (Γ K : Subgroup G) (B : Finset G)
      (n : I → ℕ) (a : ∀ i, Fin (n i) → G) (w : ∀ i, Fin (n i) → ℂ) (c : I → ℂ),
    let same := fun x y : G => ∃ γ ∈ Γ, ∃ k ∈ K, x = γ*y*k
    let small := fun x : G => ∃ b ∈ B, same x b
    let base := fun f : G → ℂ => ∀ x y, same x y → f x = f y
    let act := fun (i : I) (f : G → ℂ) (x : G) => ∑ j, w i j * f (x * a i j)
    let eig := fun f : G → ℂ => base f ∧ (∀ x, f x ≠ 0 → small x) ∧
      ∀ i x, act i f x = c i * f x
    let near := fun x : G => small x ∨ ∃ i j, ∃ k ∈ K, small (x * k * a i j)
    let cover := fun R : Finset G => (∀ r ∈ R, near r) ∧ (∀ x, near x ↔ ∃! r : ↥R, same x r.val)
    let atom := fun (b : ↥B) (x : G) => if same x b.val then (1 : ℂ) else 0
    let liftFn := fun (v : ↥B → ℂ) (x : G) => ∑ b, v b * atom b x
    IsOpen (K : Set G) → IsCompact (K : Set G) →
    (∀ b ∈ B, ∀ d ∈ B, same b d → b = d) →
    (∀ i f, base f → base (act i f)) →
    (∃ R, cover R) ∧
    ∀ R, cover R →
    let D : Matrix (I × ↥R) (↥B) ℂ := Matrix.of fun t b =>
      act t.1 (atom b) t.2.val - c t.1 * atom b t.2.val
    let M := D.conjTranspose * D
    let t := fun j : ℕ => Matrix.trace (M ^ j)
    let solve := fun u : Fin B.card → ℂ => ∀ j : Fin B.card,
      t (j.val + 1) = ∑ i, u i * t (j.val + 1 + (i.val + 1))
    let proj := fun u : Fin B.card → ℂ =>
      (1 : Matrix (↥B) (↥B) ℂ) - ∑ i, u i • M ^ (i.val + 1)
    (∃ u, solve u) ∧ ∀ u, solve u →
      let P := proj u
      let mass := (B.card : ℂ) - ∑ i, u i * t (i.val + 1)
      P * P = P ∧ P.conjTranspose = P ∧
      (∀ v, eig (liftFn v) ↔ P.mulVec v = v) ∧
      (∀ f, eig f ↔ ∃ v, f = liftFn (P.mulVec v)) ∧
      mass = (P.rank : ℂ) ∧
      (mass ≠ 0 ↔ ∃ f, f ≠ 0 ∧ eig f) ∧
      (mass ≠ 0 → ∃ b : ↥B, let f := liftFn (fun d => P d b); f b.val ≠ 0 ∧ eig f)) := by
  classical
  intro G I _ _ _ _ Γ K B n a w c same small base act eig near cover atom liftFn ho hc hd hact
  obtain ⟨he,hb0,hv,hf,_⟩ := cover424 G I Γ K B n a w c ho hc hd hact
  have hb (v : ↥B → ℂ) : base (liftFn v) := hb0 v
  refine ⟨he, ?_⟩
  intro R hr D M t solve proj
  have hn : Fintype.card ↥B = B.card := Fintype.card_coe B
  have hz (v : ↥B → ℂ) (x : G) (h : ¬small x) : liftFn v x = 0 := by
    apply Finset.sum_eq_zero
    intro b _
    have h' : ¬ same x b.val := fun e => h ⟨b.val,b.property,e⟩
    simp [atom,h']
  have hlin (v : ↥B → ℂ) (i : I) (r : ↥R) :
      D.mulVec v (i,r) = act i (liftFn v) r.val - c i * liftFn v r.val := by
    simp only [D, Matrix.mulVec, dotProduct, Matrix.of_apply,act,liftFn,
        sub_mul,Finset.sum_sub_distrib,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    · apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro b _
      ring
    · apply Finset.sum_congr rfl
      intro b _
      ring
  have hker (v : ↥B → ℂ) : eig (liftFn v) ↔ D.mulVec v = 0 := by
    constructor
    · intro h
      funext ⟨i,r⟩
      exact (hlin v i r).trans (sub_eq_zero.mpr (h.2.2 i r.val))
    · intro h
      refine ⟨hb v,fun x hx => Classical.byContradiction fun hn => hx (hz v x hn),?_⟩
      intro i x
      by_cases hx : near x
      · obtain ⟨r,hs,_⟩ := (hr.2 x).mp hx
        rw [hact i _ (hb v) x r.val hs,hb v x r.val hs]
        exact sub_eq_zero.mp ((hlin v i r).symm.trans (congrFun h (i,r)))
      · rw [hz v x (fun q => hx (Or.inl q)),mul_zero]
        apply Finset.sum_eq_zero
        intro j _
        have hh : ¬ small (x * a i j) := fun q => hx (.inr ⟨i,j,1,K.one_mem,by simpa using q⟩)
        rw [hz v _ hh,mul_zero]
  refine ⟨ex424 D B.card, ?_⟩
  intro u hu P mass
  obtain ⟨hpp,hs,hfix,hm,hnz,hdiag⟩ := proj424 D B.card hn u (solve424 D B.card hn u hu)
  have hpp' : P * P = P := hpp
  have heig (v : ↥B → ℂ) : eig (liftFn v) ↔ P.mulVec v = v := (hker v).trans (hfix v)
  have him (f : G → ℂ) : eig f ↔ ∃ v, f = liftFn (P.mulVec v) := by
    constructor
    · intro h
      have h' : f = liftFn (fun b => f b.val) := hf f h.1 h.2.1
      exact ⟨_,by rw [(heig (fun b => f b.val)).mp (h' ▸ h)]; exact h'⟩
    · rintro ⟨v,rfl⟩
      exact (heig _).mpr (by rw [Matrix.mulVec_mulVec,hpp'])
  have hall : mass ≠ 0 → ∃ b : ↥B, let f := liftFn (fun d => P d b); f b.val ≠ 0 ∧ eig f := by
    intro h
    obtain ⟨b,hb'⟩ := hdiag h
    refine ⟨b,?_,(him _).mpr ⟨Pi.single b 1, ?_⟩⟩
    · exact (hv (fun d => P d b) b).trans_ne hb'
    · rw [Matrix.mulVec_single_one];rfl
  refine ⟨hpp,hs,heig,him,hm,⟨?_,?_⟩,hall⟩
  · intro h
    obtain ⟨b,hb',he⟩ := hall h
    exact ⟨_,fun hz => hb' (congrFun hz b.val),he⟩
  · rintro ⟨f,hf',he⟩
    obtain ⟨v,rfl⟩ := (him _).mp he
    apply hnz.mpr
    intro h
    have h' : P = 0 := h
    apply hf'
    funext x
    simp [h',liftFn]
