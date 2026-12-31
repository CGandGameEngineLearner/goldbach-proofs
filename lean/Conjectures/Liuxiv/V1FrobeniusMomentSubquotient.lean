import Mathlib

theorem fmq_block (k P Q : Type) [Field k] [AddCommGroup P] [Module k P] [FiniteDimensional k P]
    [AddCommGroup Q] [Module k Q] [FiniteDimensional k Q] (G : Module.End k (P × Q))
    (h : ∀ p, (G (p, 0)).2 = 0) :
    G.charpoly = LinearMap.charpoly ((LinearMap.fst k P Q ∘ₗ G ∘ₗ LinearMap.inl k P Q : P →ₗ[k] P)) *
      LinearMap.charpoly ((LinearMap.snd k P Q ∘ₗ G ∘ₗ LinearMap.inr k P Q : Q →ₗ[k] Q)) := by
  classical
  let bP := Module.finBasis k P
  let bQ := Module.finBasis k Q
  rw [← LinearMap.charpoly_toMatrix G (bP.prod bQ), ← LinearMap.charpoly_toMatrix _ bP,
    ← LinearMap.charpoly_toMatrix _ bQ, ← Matrix.charpoly_fromBlocks_zero₂₁
      (M₁₂ := LinearMap.toMatrix bQ bP (LinearMap.fst k P Q ∘ₗ G ∘ₗ LinearMap.inr k P Q))]
  congr 1
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [LinearMap.toMatrix_apply, h]

theorem fmq_quot (k V W : Type) [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W] (F : Module.End k V)
    (A : Module.End k W) (q : V →ₗ[k] W) (hq : Function.Surjective q)
    (h : ∀ v, q (F v) = A (q v)) : A.charpoly ∣ F.charpoly := by
  obtain ⟨s, hs⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hq)
  have hs' : ∀ w, q (s w) = w := fun w => LinearMap.congr_fun hs w
  let e : V ≃ₗ[k] (LinearMap.ker q × W) :=
    { toFun := fun v => (⟨v - s (q v), by rw [LinearMap.mem_ker, map_sub, hs', sub_self]⟩, q v)
      map_add' := fun x y => by
        refine Prod.ext (Subtype.ext ?_) (map_add q x y)
        change x + y - s (q (x + y)) = (x - s (q x)) + (y - s (q y))
        rw [map_add, map_add]; abel
      map_smul' := fun c x => by
        refine Prod.ext (Subtype.ext ?_) (map_smul q c x)
        change c • x - s (q (c • x)) = c • (x - s (q x))
        rw [map_smul, map_smul, smul_sub]
      invFun := fun z => z.1.val + s z.2
      left_inv := fun v => by
        change v - s (q v) + s (q v) = v
        abel
      right_inv := fun z => by
        have hz : q (z.1.val + s z.2) = z.2 := by
          rw [map_add, hs', LinearMap.mem_ker.1 z.1.2, zero_add]
        refine Prod.ext (Subtype.ext ?_) hz
        change z.1.val + s z.2 - s (q (z.1.val + s z.2)) = z.1.val
        rw [hz]; abel }
  have hsnd : ∀ v, (e v).2 = q v := fun _ => rfl
  have hinv : ∀ z, e.symm z = z.1.val + s z.2 := fun _ => rfl
  have hG : ∀ z, (e.conj F) z = e (F (e.symm z)) := fun _ => rfl
  rw [← LinearEquiv.charpoly_conj e F, fmq_block k _ _ (e.conj F) (fun p => by
    rw [hG, hsnd, h, hinv, map_add, LinearMap.mem_ker.1 p.2, hs', map_add, map_zero]
    exact zero_add 0)]
  have hA : (LinearMap.snd k (LinearMap.ker q) W ∘ₗ (e.conj F) ∘ₗ LinearMap.inr k _ W) = A := by
    ext w
    change (e (F (e.symm (0, w)))).2 = A w
    rw [hsnd, h, hinv]
    change A (q (0 + s w)) = A w
    rw [zero_add, hs']
  rw [hA]
  exact dvd_mul_left _ _

theorem fmq_sub (k V : Type) [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (F : Module.End k V) (S : Submodule k V) (R : Module.End k S)
    (h : ∀ v : S, (R v).val = F v.val) : R.charpoly ∣ F.charpoly := by
  obtain ⟨C, hC⟩ := S.exists_isCompl
  let e := (Submodule.prodEquivOfIsCompl S C hC).symm
  have hinv : ∀ z : S × C, e.symm z = z.1.val + z.2.val := fun _ => rfl
  have hG : ∀ z, (e.conj F) z = e (F (e.symm z)) := fun _ => rfl
  have hkey : ∀ p : S, (e.conj F) (p, 0) = (R p, 0) := by
    intro p
    apply e.symm.injective
    rw [hG, LinearEquiv.symm_apply_apply, hinv, hinv]
    change F (p.val + 0) = (R p).val + 0
    rw [h, add_comm _ (0 : V), zero_add, add_comm _ (0 : V), zero_add]
  rw [← LinearEquiv.charpoly_conj e F, fmq_block k _ _ (e.conj F) (fun p => by rw [hkey])]
  have hR : (LinearMap.fst k S C ∘ₗ (e.conj F) ∘ₗ LinearMap.inl k S C) = R := by
    ext p
    change ((e.conj F) (p, 0)).1.val = (R p).val
    rw [hkey]
  rw [hR]
  exact dvd_mul_right _ _

theorem fmq_span (k E X : Type) [Field k] [AddCommGroup E] [Module k E] [FiniteDimensional k E]
    [AddCommGroup X] [Module k X] (G : Module.End k E) (j : X →ₗ[k] E) (N : ℕ)
    (hN : Module.finrank k E = N) (r : ℕ) (x : X) :
    (G ^ r) (j x) ∈ Submodule.span k {h : E | ∃ (r : ℕ) (x : X), r < N ∧ h = (G ^ r) (j x)} := by
  by_cases h1 : G.charpoly = 1
  · have h2 := G.charpoly_natDegree
    rw [h1, Polynomial.natDegree_one] at h2
    have h3 : Subsingleton E := Module.finrank_zero_iff.1 h2.symm
    rw [Subsingleton.elim ((G ^ r) (j x)) 0]
    exact Submodule.zero_mem _
  · have h2 := Polynomial.natDegree_modByMonic_lt (Polynomial.X ^ r) G.charpoly_monic h1
    rw [G.charpoly_natDegree, hN] at h2
    rw [LinearMap.pow_eq_aeval_mod_charpoly, Polynomial.aeval_eq_sum_range' h2,
      LinearMap.sum_apply]
    apply Submodule.sum_mem
    intro i hi
    rw [LinearMap.smul_apply]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, x, Finset.mem_range.1 hi, rfl⟩)


theorem Conjectures.Liuxiv.V1FrobeniusMomentSubquotient : (∀ (k H W X Y : Type) [Field k] [AddCommGroup H] [Module k H] [FiniteDimensional k H]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    (F : Module.End k H) (A : Module.End k W)
    (i : X →ₗ[k] H) (p : H →ₗ[k] Y) (u : X →ₗ[k] W) (v : W →ₗ[k] Y),
  let n := Module.finrank k H
  let m := Module.finrank k W
  Submodule.span k {w : W | ∃ (r : ℕ) (x : X), w = (A ^ r) (u x)} = ⊤ →
  (∀ w : W, (∀ r : ℕ, v ((A ^ r) w) = 0) → w = 0) →
  (∀ r : ℕ, r < n + m → ∀ x : X, p ((F ^ r) (i x)) = v ((A ^ r) (u x))) →
  let S := Submodule.span k {h : H | ∃ (r : ℕ) (x : X), r < n ∧ h = (F ^ r) (i x)}
  LinearMap.charpoly A ∣ LinearMap.charpoly F ∧
  ∃ (hs : ∀ z : S, F z.val ∈ S) (hi : ∀ x, i x ∈ S),
    ∃! q : S →ₗ[k] W, Function.Surjective q ∧ (∀ x, q ⟨i x, hi x⟩ = u x) ∧
      ∀ z : S, q ⟨F z.val, hs z⟩ = A (q z) ∧ v (q z) = p z.val) := by
  intro k H W X Y _ _ _ _ _ _ _ _ _ _ _ F A i p u v n m hspan hobs hmom S
  have hSall : ∀ r x, (F ^ r) (i x) ∈ S := fun r x => fmq_span k H X F i n rfl r x
  have hs : ∀ z ∈ S, F z ∈ S := by
    intro z hz
    refine Submodule.span_induction (p := fun z _ => F z ∈ S) ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨r, x, _, rfl⟩
      have h := hSall (r + 1) x
      rwa [pow_succ'] at h
    · rw [map_zero]; exact S.zero_mem
    · intro a b _ _ ha hb
      rw [map_add]; exact S.add_mem ha hb
    · intro c a _ ha
      rw [map_smul]; exact S.smul_mem c ha
  have hi : ∀ x, i x ∈ S := fun x => hSall 0 x
  let G : Module.End k (H × W) := LinearMap.prodMap F A
  have hGp : ∀ (r : ℕ) (z : H × W), (G ^ r) z = ((F ^ r) z.1, (A ^ r) z.2) := by
    intro r
    induction r with
    | zero => intro z; rfl
    | succ r ih => intro z; rw [pow_succ', Module.End.mul_apply, ih, pow_succ', pow_succ']; rfl
  let j : X →ₗ[k] H × W := i.prod u
  let T := Submodule.span k {h : H × W | ∃ (r : ℕ) (x : X), h = (G ^ r) (j x)}
  let φ : H × W →ₗ[k] Y := p ∘ₗ LinearMap.fst k H W - v ∘ₗ LinearMap.snd k H W
  have hφ : ∀ z ∈ T, φ z = 0 := by
    intro z hz
    have h1 : T ≤ LinearMap.ker φ := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨r, x, rfl⟩
      have h2 := fmq_span k (H × W) X G j (n + m) Module.finrank_prod r x
      refine (Submodule.span_le.2 ?_ : _ ≤ LinearMap.ker φ) h2
      rintro _ ⟨t, y, ht, rfl⟩
      change φ _ = 0
      rw [hGp]
      change p ((F ^ t) (i y)) - v ((A ^ t) (u y)) = 0
      rw [hmom t ht y, sub_self]
    exact h1 hz
  have hTs : ∀ z ∈ T, G z ∈ T := by
    intro z hz
    have h1 : T ≤ T.comap G := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨r, x, rfl⟩
      refine Submodule.subset_span ⟨r + 1, x, ?_⟩
      rw [pow_succ']; rfl
    exact h1 hz
  have hTp : ∀ (r : ℕ), ∀ z ∈ T, (G ^ r) z ∈ T := by
    intro r
    induction r with
    | zero => intro z hz; exact hz
    | succ r ih => intro z hz; rw [pow_succ']; exact hTs _ (ih z hz)
  have hTv : ∀ z ∈ T, v z.2 = p z.1 := fun z hz => (sub_eq_zero.1 (hφ z hz)).symm
  have hT0 : ∀ z ∈ T, z.1 = 0 → z.2 = 0 := by
    intro z hz h0
    apply hobs
    intro r
    have h1 := hTv _ (hTp r z hz)
    rw [hGp] at h1
    rw [h0] at h1
    exact h1.trans (by rw [map_zero, map_zero])
  have hTS : ∀ z ∈ T, z.1 ∈ S := by
    intro z hz
    have h1 : T ≤ S.comap (LinearMap.fst k H W) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨r, x, rfl⟩
      change ((G ^ r) (j x)).1 ∈ S
      rw [hGp]
      exact hSall r x
    exact h1 hz
  let f : T →ₗ[k] S := (LinearMap.fst k H W ∘ₗ T.subtype).codRestrict S (fun z => hTS z.1 z.2)
  have hf : ∀ z : T, (f z).val = z.val.1 := fun _ => rfl
  have hfinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    have h1 : z.val.1 = 0 := by rw [← hf, hz]; rfl
    exact Subtype.ext (Prod.ext h1 (hT0 _ z.2 h1))
  have hgen : ∀ r x, ((F ^ r) (i x), (A ^ r) (u x)) ∈ T := by
    intro r x
    refine Submodule.subset_span ⟨r, x, ?_⟩
    rw [hGp]; rfl
  have hfsurj : Function.Surjective f := by
    intro s
    have h1 : S ≤ T.map (LinearMap.fst k H W) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨r, x, _, rfl⟩
      exact ⟨_, hgen r x, rfl⟩
    obtain ⟨z, hz, hz'⟩ := h1 s.2
    exact ⟨⟨z, hz⟩, Subtype.ext hz'⟩
  let e : T ≃ₗ[k] S := LinearEquiv.ofBijective f ⟨hfinj, hfsurj⟩
  let q : S →ₗ[k] W := LinearMap.snd k H W ∘ₗ T.subtype ∘ₗ e.symm.toLinearMap
  have hq : ∀ (z : H × W) (hz : z ∈ T), q ⟨z.1, hTS z hz⟩ = z.2 := by
    intro z hz
    have h1 : e.symm ⟨z.1, hTS z hz⟩ = ⟨z, hz⟩ := (LinearEquiv.symm_apply_eq e).2 rfl
    change (e.symm ⟨z.1, hTS z hz⟩).val.2 = z.2
    rw [h1]
  have hqS : ∀ s : S, (s.val, q s) ∈ T := by
    intro s
    have h1 : (e (e.symm s)).val = s.val := by rw [LinearEquiv.apply_symm_apply]
    have h2 : (s.val, q s) = (e.symm s).val := Prod.ext h1.symm rfl
    rw [h2]
    exact (e.symm s).2
  have hqF : ∀ z : S, q ⟨F z.val, hs z z.2⟩ = A (q z) := fun z => hq _ (hTs _ (hqS z))
  have hqg : ∀ r x, q ⟨(F ^ r) (i x), hSall r x⟩ = (A ^ r) (u x) := fun r x => hq _ (hgen r x)
  have hqsurj : Function.Surjective q := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hspan]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨r, x, rfl⟩
    exact ⟨_, hqg r x⟩
  constructor
  · let R : Module.End k S := F.restrict hs
    exact (fmq_quot k S W R A q hqsurj hqF).trans (fmq_sub k H F S R (fun _ => rfl))
  · refine ⟨fun z => hs z z.2, hi, q, ⟨hqsurj, fun x => hqg 0 x,
      fun z => ⟨hqF z, hTv _ (hqS z)⟩⟩, ?_⟩
    rintro q' ⟨_, h1, h2⟩
    have h3 : ∀ r x, q' ⟨(F ^ r) (i x), hSall r x⟩ = (A ^ r) (u x) := by
      intro r
      induction r with
      | zero => intro x; exact h1 x
      | succ r ih =>
        intro x
        have h4 := (h2 ⟨(F ^ r) (i x), hSall r x⟩).1
        rw [ih x] at h4
        have h5 : (⟨(F ^ (r + 1)) (i x), hSall (r + 1) x⟩ : S) =
            ⟨F ((F ^ r) (i x)), hs _ (hSall r x)⟩ := Subtype.ext
              (LinearMap.congr_fun (pow_succ' F r) (i x))
        rw [h5]
        exact h4.trans (by rw [pow_succ']; rfl)
    have h5 : ∀ z (hz : z ∈ S), q' ⟨z, hz⟩ = q ⟨z, hz⟩ := by
      intro z hz
      refine Submodule.span_induction (p := fun z hz => q' ⟨z, hz⟩ = q ⟨z, hz⟩) ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨r, x, _, rfl⟩
        exact (h3 r x).trans (hqg r x).symm
      · exact (map_zero q').trans (map_zero q).symm
      · intro a b ha hb h6 h7
        have h8 : (⟨a + b, S.add_mem ha hb⟩ : S) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
        rw [h8, map_add, map_add, h6, h7]
      · intro c a ha h6
        have h8 : (⟨c • a, S.smul_mem c ha⟩ : S) = c • ⟨a, ha⟩ := rfl
        rw [h8, map_smul, map_smul, h6]
    exact LinearMap.ext fun z => h5 z.1 z.2
