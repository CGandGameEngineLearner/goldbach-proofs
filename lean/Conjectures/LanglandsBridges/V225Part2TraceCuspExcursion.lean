import Mathlib

set_option maxHeartbeats 1600000 in
theorem Cusp630.orbit : (by
  classical
  exact
    ∀ (k G Y X : Type) [Field k] [CharZero k] [Group G] [MulAction G Y]
      (r : X → Y) (q : Y → X) (K : Y → Y → k),
      (∀ x, q (r x) = x) →
      (∀ a b, q a = q b ↔ ∃ g : G, g • a = b) →
      (∀ x, Finite (MulAction.stabilizer G (r x))) →
      (∀ a, (Function.support (K a)).Finite ∧ (Function.support (fun b => K b a)).Finite) →
      (∀ (g : G) a b, K (g • a) (g • b) = K a b) →
      let m := fun x => Nat.card (MulAction.stabilizer G (r x))
      let T := fun (J : Y → Y → k) (h : X → k) x => ∑ᶠ b, J (r x) b * h (q b)
      let d := fun x y : X => if y = x then (1 : k) else 0
      ∀ x, (Function.support (T K (d x))).Finite ∧
        ∀ f : X → k, (∑ᶠ y, T K (d x) y * f y / (m y : k)) =
          T (fun a b => K b a) f x / (m x : k)) := by
  classical
  intro k G Y X _ _ _ _ r q K hr horb hstab hK hinv m T d x
  have qsm (z : X) (g : G) : q (g • r z) = z :=
    ((horb _ _).mpr ⟨g, rfl⟩).symm.trans (hr z)
  have mne (z : X) : (m z : k) ≠ 0 := by
    let : Finite (MulAction.stabilizer G (r z)) := hstab z
    exact_mod_cast (Nat.card_pos (α := MulAction.stabilizer G (r z))).ne'
  have count (z : X) (F : Y → k) (hF : (Function.support F).Finite) :
      (∑ᶠ g : G, F (g • r z)) =
        (m z : k) * ∑ b ∈ hF.toFinset with q b = z, F b := by
    let s := hF.toFinset.filter (fun b => q b = z)
    let R := MulAction.stabilizer G (r z)
    let : Finite R := hstab z
    let : Fintype R := Fintype.ofFinite R
    have lift : ∀ b : s, ∃ u : G, u • r z = b.val := by
      intro b
      exact (horb _ _).mp ((hr z).trans (Finset.mem_filter.mp b.property).2.symm)
    choose u hu using lift
    let e : s × R → G := fun p => u p.1 * p.2.val
    have he (p : s × R) : e p • r z = p.1.val := by
      rw [show e p = u p.1 * p.2.val by rfl, mul_smul, MulAction.mem_stabilizer_iff.mp p.2.property, hu]
    have hi : Function.Injective e := by
      intro p t h
      have hl : p.1 = t.1 := Subtype.ext (by rw [← he p, ← he t, h])
      apply Prod.ext hl
      apply Subtype.ext
      change u p.1 * p.2.val = u t.1 * t.2.val at h
      rwa [hl, mul_left_cancel_iff] at h
    have hs : Function.support (fun g : G => F (g • r z)) ⊆
        ↑((Finset.univ : Finset (s × R)).image e) := by
      intro g hg
      let b : s := ⟨g • r z, Finset.mem_filter.mpr
        ⟨hF.mem_toFinset.mpr hg, qsm z g⟩⟩
      have hb : (u b)⁻¹ * g ∈ R := by
        apply MulAction.mem_stabilizer_iff.mpr
        rw [mul_smul, inv_smul_eq_iff, hu]
      exact Finset.mem_image.mpr ⟨(b, ⟨_, hb⟩), Finset.mem_univ _, mul_inv_cancel_left _ _⟩
    rw [finsum_eq_sum_of_support_subset _ hs, Finset.sum_image hi.injOn, Fintype.sum_prod_type]
    change _ = (Nat.card R : k) * ∑ b ∈ s, F b
    simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
    rw [← Finset.mul_sum, Finset.sum_coe_sort]
  let C := (hK (r x)).2.toFinset
  let R := fun y => ∑ b ∈ C with q b = y, K b (r x)
  have bal (y : X) : (m x : k) * T K (d x) y = (m y : k) * R y := by
    let A := (hK (r y)).1.toFinset
    have hA : Function.support (fun b => K (r y) b * d x (q b)) ⊆ (A : Set Y) := by
      intro b hb
      apply (hK (r y)).1.mem_toFinset.mpr
      exact Function.support_mul_subset_left (K (r y)) (fun b => d x (q b)) hb
    have ht : T K (d x) y = ∑ b ∈ A with q b = x, K (r y) b := by
      unfold T
      rw [finsum_eq_sum_of_support_subset _ hA, Finset.sum_filter]
      simp [d]
    rw [ht, ← count x (K (r y)) (hK (r y)).1]
    change _ = (m y : k) * ∑ b ∈ C with q b = y, K b (r x)
    rw [← count y (fun b => K b (r x)) (hK (r x)).2]
    apply finsum_eq_of_bijective (Equiv.inv G) (Equiv.inv G).bijective
    intro g
    change K (r y) (g • r x) = K (g⁻¹ • r y) (r x)
    simpa only [inv_smul_smul] using (hinv g⁻¹ (r y) (g • r x)).symm
  have hsub : Function.support (T K (d x)) ⊆ (C.image q : Set X) := by
    intro y hy
    by_contra h
    have hR : R y = 0 := by
      apply Finset.sum_eq_zero
      intro b hb
      obtain ⟨hb', hq⟩ := Finset.mem_filter.mp hb
      exact (h (Finset.mem_image.mpr ⟨b,hb',hq⟩)).elim
    exact (mul_ne_zero (mne x) (Function.mem_support.mp hy))
      ((bal y).trans (by rw [hR, mul_zero]))
  refine ⟨(C.image q).finite_toSet.subset hsub, ?_⟩
  intro f
  have hs : Function.support (fun y => T K (d x) y * f y / (m y : k)) ⊆ (C.image q : Set X) := by
    intro y hy
    apply hsub
    apply Function.mem_support.mpr
    intro h
    exact hy (by simp [h])
  have hc : Function.support (fun b => K b (r x) * f (q b)) ⊆ (C : Set Y) := by
    intro b hb
    exact (hK (r x)).2.mem_toFinset.mpr
      (Function.support_mul_subset_left (fun b => K b (r x)) (fun b => f (q b)) hb)
  rw [finsum_eq_sum_of_support_subset _ hs]
  change _ = (∑ᶠ b, K b (r x) * f (q b)) / (m x : k)
  rw [finsum_eq_sum_of_support_subset _ hc,
    ← Finset.sum_fiberwise_of_maps_to (s := C) (t := C.image q) (g := q)
      (fun b hb => Finset.mem_image_of_mem q hb), Finset.sum_div]
  apply Finset.sum_congr rfl
  intro y _
  have hsum : (∑ b ∈ C with q b = y, K b (r x) * f (q b)) = R y * f y := by
    unfold R
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun b hb => by rw [(Finset.mem_filter.mp hb).2]
  rw [hsum, div_eq_div_iff (mne y) (mne x)]
  calc
    _ = ((m x : k) * T K (d x) y) * f y := by ring
    _ = _ := by rw [bal y]; ring

/-
The joint eigenvector lemma is adapted from Goldbach Proofs,
Conjectures.LanglandsBridges.PrescribedJointEigenvector,
official proof sub_3783485795078ac36f726519e74d23d0, Apache-2.0.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/LanglandsBridges/PrescribedJointEigenvector.lean
We renamed the lemma for this proof.
-/

theorem Cusp630.joint : (by
  classical
  exact
    ∀ (K V I : Type) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (A : I → Module.End K V) (c : I → K) (φ : V →ₗ[K] K),
      (∀ i j, Function.Commute (A i) (A j)) →
      φ ≠ 0 →
      (∀ i x, φ (A i x) = c i * φ x) →
      let E := fun (i : I) (x : V) => A i x = c i • x
      (∃ x : V, x ≠ 0 ∧ ∀ i, E i x) ∧
      ∃ J : Finset I, J.card < Module.finrank K V ∧
        ∀ x : V, ((∀ i ∈ J, E i x) ↔ ∀ i, E i x)) := by
  classical
  intro K V I _ _ _ _ A c φ hcomm hφ he
  let B : I → Module.End K V := fun i => A i - c i • (1 : Module.End K V)
  have applyB (i : I) (v : V) : B i v = A i v - c i • v := by simp [B]
  have comm (i j : I) : Commute (B i) (B j) := by
    apply LinearMap.ext
    intro x
    simp only [mul_apply_eq_comp,applyB,map_sub,map_smul,smul_sub]
    rw [hcomm i j x,smul_comm (c i) (c j)]
    abel
  let stable (S : Submodule K V) := ∀ i : I, ∀ x ∈ S, B i x ∈ S
  let P (n : ℕ) := ∃ S : Submodule K V, stable S ∧ (∃ x ∈ S, φ x ≠ 0) ∧ Module.finrank K S = n
  have pex : ∃ n, P n := by
    obtain ⟨x,hx⟩ : ∃ x, φ x ≠ 0 := by
      by_contra! h;exact hφ (LinearMap.ext h)
    exact ⟨_,⊤,fun _ _ _ => trivial,⟨x,trivial,hx⟩,rfl⟩
  obtain ⟨S,hS,⟨x,hx,hφx⟩,hd⟩ := Nat.find_spec pex
  have nil (i : I) : ∃ n : ℕ, ∀ y ∈ S, (B i ^ n) y = 0 := by
    let R (n : ℕ) := S.map (B i ^ n)
    have rex : ∃ d, ∃ n : ℕ, Module.finrank K (R n) = d := ⟨_,0,rfl⟩
    obtain ⟨n,hn⟩ := Nat.find_spec rex
    have eq : R (n+1) = R n := by
      apply Submodule.eq_of_le_of_finrank_le
      · rintro y ⟨z,hz,rfl⟩
        exact ⟨B i z,hS i z hz, by simp [pow_succ]⟩
      · rw [hn]
        exact Nat.find_min' rex ⟨n+1,rfl⟩
    have hy : (B i ^ n) x ∈ R n := ⟨x,hx,rfl⟩
    rw [← eq] at hy
    obtain ⟨z,hz,hz'⟩ := hy
    rw [pow_succ,mul_apply_eq_comp] at hz'
    let U := S ⊓ LinearMap.ker (B i ^ n)
    have su : stable U := by
      intro j y hy
      refine ⟨hS j y hy.1,?_⟩
      have hz0 : (B i ^ n) y = 0 := hy.2
      change (B i ^ n) (B j y) = 0
      rw [← mul_apply_eq_comp,((comm i j).pow_left n).eq,mul_apply_eq_comp,hz0,map_zero]
    have huu : x - B i z ∈ U :=
      ⟨S.sub_mem hx (hS i z hz),LinearMap.mem_ker.mpr (by rw [map_sub,hz',sub_self])⟩
    have ne : φ (x - B i z) ≠ 0 := by
      simpa [applyB,he] using hφx
    have e : U = S := Submodule.eq_of_le_of_finrank_le inf_le_left (by
      rw [hd]; exact Nat.find_min' pex ⟨U,su,⟨_,huu,ne⟩,rfl⟩)
    exact ⟨n,fun y hy => (show y ∈ U from e.symm ▸ hy).2⟩
  let R (J : Finset I) : Submodule K V :=
    ⨅ i ∈ J, LinearMap.ker (B i)
  have mem (J : Finset I) (y : V) : y ∈ R J ↔ ∀ i ∈ J, B i y = 0 := by
    simp [R,Submodule.mem_iInf]
  let Q (d : ℕ) := ∃ J : Finset I, Module.finrank K (R J) = d ∧
    J.card + d ≤ Module.finrank K V ∧ ∃ y ∈ S, y ∈ R J ∧ y ≠ 0
  have qex : ∃ d, Q d := by
    refine ⟨_,∅,rfl,?_,x,hx,(mem _ _).mpr (by simp),?_⟩
    · simpa using (R ∅).finrank_le
    · rintro rfl; simp at hφx
  obtain ⟨J,hJ,hbound,y,hy,yJ,yne⟩ := Nat.find_spec qex
  have allJ (t : V) (ht : t ∈ R J) (i : I) : B i t = 0 := by
    by_contra bad
    have sub : R (insert i J) < R J := by
      refine lt_of_le_not_ge (fun u hu => (mem _ _).mpr fun j hj =>
        (mem _ _).mp hu j (Finset.mem_insert_of_mem hj)) ?_
      intro h;exact bad ((mem _ _).mp (h ht) i (Finset.mem_insert_self _ _))
    have lt := Submodule.finrank_lt_finrank_of_lt sub
    obtain ⟨n,hn⟩ := nil i
    have ex : ∃ m : ℕ, (B i ^ m) y = 0 := ⟨n,hn y hy⟩
    have pd : 0 < Nat.find ex := by
      by_contra! f
      have u := Nat.find_spec ex
      rw [Nat.eq_zero_of_le_zero f,pow_zero,one_apply_eq_self] at u; exact yne u
    let m := Nat.find ex - 1
    have eqm : Nat.find ex = m+1 := by unfold m;omega
    have z := Nat.find_spec ex
    rw [eqm,pow_succ',mul_apply_eq_comp] at z
    have aux (k : ℕ) : (B i ^ k) y ∈ S := by
      induction k with
      | zero => simpa
      | succ k ih => rw [pow_succ',mul_apply_eq_comp];exact hS i _ ih
    apply (not_le_of_gt (show Module.finrank K (R (insert i J)) < Nat.find qex by omega))
    apply Nat.find_min' qex
    refine ⟨insert i J,rfl,?_,_,aux m,(mem _ _).mpr ?_,?_⟩
    · have := Finset.card_insert_le i J;omega
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact z
      rw [← mul_apply_eq_comp,((comm j i).pow_right m).eq,mul_apply_eq_comp,(mem _ _).mp yJ _ hj,map_zero]
    · exact Nat.find_min ex (show m < Nat.find ex by omega)
  have hpos : 0 < Module.finrank K (R J) := by
    have : Nontrivial (R J) := ⟨⟨⟨y,yJ⟩,0,fun h => yne (congrArg Subtype.val h)⟩⟩
    exact Module.finrank_pos
  have conv (i : I) (u : V) : B i u = 0 ↔ A i u = c i • u := by rw [applyB,sub_eq_zero]
  exact ⟨⟨y,yne,fun i => (conv i y).mp (allJ y yJ i)⟩,
    J,by omega,fun u => ⟨fun h i => (conv i u).mp (allJ u ((mem J u).mpr fun j hj => (conv j u).mpr (h j hj)) i), fun h i _ => h i⟩⟩

set_option maxHeartbeats 2400000 in
theorem Conjectures.LanglandsBridges.V225Part2TraceCuspExcursion : (by
  classical
  exact
    ∀ (k G Y X J D W Γ I : Type) [Field k] [CharZero k] [TopologicalSpace k]
      [T2Space k] [IsTopologicalRing k] [Group G] [MulAction G Y] [TopologicalSpace Γ]
      (e : k ≃+* ℂ) (p : X → Y) (q : Y → X) (K : D → Y → Y → k) (lam : D → k)
      (n : J → ℕ) (y : ∀ j, Fin (n j) → X) (V : Submodule k (X → k))
      [FiniteDimensional k V] (f : X → k) (ι : W → Γ) (r : I → ℕ)
      (A : ∀ i, (Fin (r i) → Γ) → Module.End k V) (c : ∀ i, (Fin (r i) → Γ) → k),
      let m := fun x => Nat.card (MulAction.stabilizer G (p x))
      let T := fun d (h : X → k) x => ∑ᶠ b, K d (p x) b * h (q b)
      let L := fun h : X → k => ∑ᶠ x, h x * f x / (m x : k)
      (∀ x, q (p x) = x) → (∀ a b, q a = q b ↔ ∃ g : G, g • a = b) →
      (∀ x, Finite (MulAction.stabilizer G (p x))) →
      (∀ d a, (Function.support (K d a)).Finite) →
      (∀ d a b, K d a b = K d b a) →
      (∀ d (g : G) a b, K d (g • a) (g • b) = K d a b) →
      (∀ h, h ∈ V ↔ ∀ j, ∑ i, h (y j i) = 0) →
      (∀ v : V, (Function.support v.val).Finite) →
      (∀ h, (∀ d, T d h = lam d • h) → h ∈ V) →
      f ≠ 0 → (∀ d h, (Function.support h).Finite → L (T d h) = lam d * L h) →
      DenseRange ι → (∀ i j g h, Function.Commute (A i g) (A j h)) →
      (∀ i v x, Continuous (fun g => (A i g v).val x)) → (∀ i, Continuous (c i)) →
      (∀ i (w : Fin (r i) → W) v, L (A i (ι ∘ w) v).val = c i (ι ∘ w) * L v.val) →
      (∀ d, T d f = lam d • f) ∧ f ∈ V ∧ (∃ v : V, L v.val ≠ 0) ∧
      (∀ i g v, L (A i g v).val = c i g * L v.val) ∧
      ∃ v : V, v ≠ 0 ∧ ∀ i g, A i g v = c i g • v) := by
  classical
  intro k G Y X J D W Γ I _ _ _ _ _ _ _ _ e p q K lam n y V _ f ι r A c m T L
    hp hq hm hK hs hi hv hf hcusp hne hdual hd hcomm ha hcont hwe
  have hmpos (x : X) : 0 < m x := by
    let : Finite (MulAction.stabilizer G (p x)) := hm x
    exact Nat.card_pos
  have eigen (d : D) : T d f = lam d • f := by
    funext x
    let δ := fun z => if z = x then (1:k) else 0
    have hδ : (Function.support δ).Finite := by
      refine (Set.finite_singleton x).subset ?_
      intro z hz
      by_contra h
      exact hz (ite_eq_right h)
    have hl : L δ = f x / (m x : k) := by
      unfold L
      rw [finsum_eq_single _ x (fun z hz => by simp [δ,hz])]
      simp [δ]
    have hK' (a) : (Function.support (K d a)).Finite ∧
        (Function.support (fun b => K d b a)).Finite := by
      refine ⟨hK d a,?_⟩
      rw [show (fun b => K d b a) = K d a from funext fun b => hs d b a]
      exact hK d a
    have ht := (Cusp630.orbit k G Y X p q (K d) hp hq hm hK' (hi d) x).2 f
    rw [show (fun a b => K d b a) = K d from funext fun a => funext fun b => hs d b a] at ht
    change L (T d δ) = T d f x / (m x : k) at ht
    rw [hdual d δ hδ, hl, ← mul_div_assoc] at ht
    exact (div_left_inj' (show (m x : k) ≠ 0 by exact_mod_cast (hmpos x).ne')).mp ht.symm
  have hfv := hcusp f eigen
  have hfs : (Function.support f).Finite := hf ⟨f,hfv⟩
  let S := hfs.toFinset
  have rewriteL (h : X → k) : L h = ∑ x ∈ S, h x * f x / (m x : k) := by
    apply finsum_eq_sum_of_support_subset
    intro x hx
    by_contra h
    have he : f x = 0 := by simpa [S,Function.support] using h
    exact hx (by simp [he])
  let u (x : X) := e.symm (starRingEnd ℂ (e (f x)))
  have hu : u ∈ V := by
    apply (hv u).mpr
    intro j
    simp only [u,← map_sum, (hv f).mp hfv j, map_zero]
  have hn : L u ≠ 0 := by
    have hpos : 0 < ∑ x ∈ S, Complex.normSq (e (f x)) / (m x : ℝ) := by
      obtain ⟨x,hx⟩ : ∃ x, f x ≠ 0 := by
        by_contra! h
        exact hne (funext h)
      refine Finset.sum_pos' (fun z _ => div_nonneg (Complex.normSq_nonneg _) (Nat.cast_nonneg _))
        ⟨x,by simpa [S,Function.support] using hx,div_pos (Complex.normSq_pos.mpr ?_) ?_⟩
      · exact (map_ne_zero_iff e e.injective).mpr hx
      · exact_mod_cast hmpos x
    have heq : e (L u) = ((∑ x ∈ S, Complex.normSq (e (f x)) / (m x : ℝ) : ℝ) : ℂ) := by
      rw [rewriteL, map_sum, Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro x _
      simp only [u,map_div₀,map_mul,RingEquiv.apply_symm_apply,map_natCast,
        Complex.ofReal_div,Complex.ofReal_natCast,mul_comm (starRingEnd ℂ _),Complex.mul_conj]
    intro hz
    rw [hz,map_zero] at heq
    exact hpos.ne' (Complex.ofReal_injective (heq.symm.trans Complex.ofReal_zero.symm))
  have all (i) (g) (v : V) : L (A i g v).val = c i g * L v.val := by
    have dr : DenseRange (fun w : Fin (r i) → W => ι ∘ w) :=
      DenseRange.piMap (f := fun _ : Fin (r i) => ι) (fun _ => hd)
    have cl : Continuous fun t => L (A i t v).val := by
      simp_rw [rewriteL]
      apply continuous_finsetSum
      intro x _
      simp only [div_eq_mul_inv]
      exact ((ha i v x).mul continuous_const).mul continuous_const
    exact congrFun (dr.equalizer cl ((hcont i).mul continuous_const)
      (funext fun w => hwe i w v)) g
  refine ⟨eigen,hfv,⟨⟨u,hu⟩,hn⟩,all,?_⟩
  let ψ : V →ₗ[k] k :=
    { toFun := fun v => L v.val
      map_add' := by
        intro a b
        simp only [rewriteL,Submodule.coe_add,Pi.add_apply,add_mul,add_div,Finset.sum_add_distrib]
      map_smul' := by
        intro t a
        simp only [rewriteL,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,
          RingHom.id_apply,Finset.mul_sum,mul_assoc,mul_div_assoc] }
  have hψ : ψ ≠ 0 := fun he => hn (DFunLike.congr_fun he ⟨u,hu⟩)
  let M := (i : I) × (Fin (r i) → Γ)
  obtain ⟨v,hv',hvv⟩ := (Cusp630.joint k V M (fun z => A z.1 z.2) (fun z => c z.1 z.2) ψ
    (fun z w => hcomm _ _ _ _) hψ (fun z v => all _ _ v)).1
  exact ⟨v,hv',fun i g => hvv ⟨i,g⟩⟩
