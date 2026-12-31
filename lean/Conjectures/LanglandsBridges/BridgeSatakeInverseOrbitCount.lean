import Mathlib

theorem Conjectures.LanglandsBridges.BridgeSatakeInverseOrbitCount : (by
  classical
  exact
    ∀ (G : Type) [Group G] (K B : Subgroup G)
      (δ χ : B →* ℂˣ),
      let U := K.subgroupOf B
      let orbit := fun b : B => Set.range (fun u : U => (↑(u.val * b) : B ⧸ U))
      let reps := fun (g : G) (n : ℕ) (b : Fin n → B) =>
        (∀ z, z ∈ DoubleCoset.doubleCoset g K K ↔ ∃ i, (b i).val⁻¹ * z ∈ K) ∧
        ∀ i j, (b i).val⁻¹ * (b j).val ∈ K → i = j
      (∀ u ∈ U, δ u = 1 ∧ χ u = 1) →
      (∀ b, (orbit b).Finite ∧
        (Nat.card (orbit b) : ℂ) * (δ b).val ^ 2 = (Nat.card (orbit b⁻¹) : ℂ)) →
      ∀ (g : G) (m n : ℕ) (b : Fin m → B) (c : Fin n → B),
        reps g m b → reps g⁻¹ n c →
        ∑ j, (δ (c j)).val * (χ (c j)).val =
          ∑ i, (δ (b i)).val * (χ (b i)).val⁻¹) := by
  classical
  intro G _ K B δ χ U orbit reps hchar hn g m n b c hb hc
  let N := fun t : B => (Nat.card (orbit t) : ℂ)
  have pos (t) : N t ≠ 0 := by
    haveI : Finite (orbit t) := (hn t).1
    haveI : Nonempty (orbit t) := ⟨⟨_,Set.mem_range_self (1 : U)⟩⟩
    unfold N
    exact_mod_cast (Nat.card_pos (α := orbit t)).ne'
  have mem (x t : B) : (↑x : B ⧸ U) ∈ orbit t ↔
      x ∈ DoubleCoset.doubleCoset t U U := by
    constructor
    · rintro ⟨u,hu⟩
      exact DoubleCoset.mem_doubleCoset.mpr
        ⟨u,u.property,(u.val*t)⁻¹*x,QuotientGroup.eq.mp hu,by group⟩
    · intro h
      obtain ⟨u,hu,v,hv,rfl⟩ := DoubleCoset.mem_doubleCoset.mp h
      exact ⟨⟨u,hu⟩,QuotientGroup.eq.mpr (by change (u*t)⁻¹*(u*t*v) ∈ U;rw [inv_mul_cancel_left];exact hv)⟩
  have eqN {x t : B} (h : x ∈ DoubleCoset.doubleCoset t U U) : N x = N t := by
    have e : orbit x = orbit t := by
      ext q
      obtain ⟨y,rfl⟩ := Quotient.exists_rep q
      rw [mem,mem,DoubleCoset.doubleCoset_eq_of_mem h]
    unfold N
    rw [e]
  have inv {H : Type} [Group H] (L : Subgroup H) {x t : H}
      (h : x ∈ DoubleCoset.doubleCoset t L L) : x⁻¹ ∈ DoubleCoset.doubleCoset t⁻¹ L L := by
    obtain ⟨u,hu,v,hv,rfl⟩ := DoubleCoset.mem_doubleCoset.mp h
    exact DoubleCoset.mem_doubleCoset.mpr ⟨v⁻¹,L.inv_mem hv,u⁻¹,L.inv_mem hu,by group⟩
  have card {a : G} {d : ℕ} {r : Fin d → B} (hr : reps a d r) (t : B)
      (ht : t.val ∈ DoubleCoset.doubleCoset a K K) :
      ((Finset.univ.filter (fun i => (↑(r i) : B ⧸ U) ∈ orbit t)).card : ℂ) = N t := by
    let P := Finset.univ.filter (fun i => (↑(r i) : B ⧸ U) ∈ orbit t)
    let f : ↥P → orbit t := fun i =>
      ⟨(↑(r i.val) : B ⧸ U),(Finset.mem_filter.mp i.property).2⟩
    have hf : Function.Bijective f := by
      constructor
      · intro i j e
        have h : (r i.val)⁻¹ * r j.val ∈ U := QuotientGroup.eq.mp (congrArg Subtype.val e)
        exact Subtype.ext (hr.2 _ _ h)
      · rintro ⟨_,u,rfl⟩
        have hh : (u.val*t).val ∈ DoubleCoset.doubleCoset a K K := by
          obtain ⟨l,hl,w,hw,e⟩ := DoubleCoset.mem_doubleCoset.mp ht
          exact DoubleCoset.mem_doubleCoset.mpr
            ⟨u.val.val*l,K.mul_mem u.property hl,w,hw,by rw [Subgroup.coe_mul,e];group⟩
        obtain ⟨i,hi⟩ := (hr.1 _).mp hh
        have e : (↑(r i) : B ⧸ U) = ↑(u.val*t) := QuotientGroup.eq.mpr hi
        have h : i ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [e];exact ⟨u,rfl⟩⟩
        exact ⟨⟨i,h⟩,Subtype.ext e⟩
    unfold N
    rw [← Nat.card_congr (Equiv.ofBijective f hf),Nat.card_eq_fintype_card,Fintype.card_coe]
  let F (i : Fin m) (j : Fin n) := if (↑(b i) : B ⧸ U) ∈ orbit (c j)⁻¹ then
    (δ (c j)).val * (χ (c j)).val / N (c j)⁻¹ else 0
  have hcol (j) : ∑ i, F i j = (δ (c j)).val * (χ (c j)).val := by
    have ht := (hc.1 (c j).val).mpr ⟨j,by simp⟩
    have h : ((c j)⁻¹).val ∈ DoubleCoset.doubleCoset g K K := by simpa using inv K ht
    unfold F
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,card hb _ h]
    field_simp [pos]
  have hrow (i) : ∑ j, F i j = (δ (b i)).val * (χ (b i)).val⁻¹ := by
    have e (j) : F i j = if (↑(c j) : B ⧸ U) ∈ orbit (b i)⁻¹ then
        (δ (b i)).val * (χ (b i)).val⁻¹ / N (b i)⁻¹ else 0 := by
      have swap (x y : B) (h : (↑x : B ⧸ U) ∈ orbit y⁻¹) : (↑y : B ⧸ U) ∈ orbit x⁻¹ := by
        apply (mem _ _).mpr
        have h' := inv U ((mem _ _).mp h)
        rw [inv_inv] at h'
        rw [DoubleCoset.doubleCoset_eq_of_mem h']
        exact DoubleCoset.mem_doubleCoset_self _ _ _
      unfold F
      rw [show (↑(b i) : B ⧸ U) ∈ orbit (c j)⁻¹ ↔ (↑(c j) : B ⧸ U) ∈ orbit (b i)⁻¹ from
        ⟨swap _ _,swap _ _⟩]
      split
      · rename_i h
        rw [← eqN ((mem _ _).mp (swap _ _ h))]
        obtain ⟨u,hu,v,hv,hc'⟩ := DoubleCoset.mem_doubleCoset.mp ((mem _ _).mp h)
        rw [hc',map_mul,map_mul,map_mul,map_mul,(hchar u hu).1,(hchar u hu).2,
          (hchar v hv).1,(hchar v hv).2,one_mul,one_mul,mul_one,mul_one,map_inv,map_inv,
          Units.val_inv_eq_inv_val,Units.val_inv_eq_inv_val]
        have ht : N (b i) * (δ (b i)).val ^ 2 = N (b i)⁻¹ := (hn _).2
        rw [← ht]
        field_simp [pos]
      · rfl
    have ht := (hb.1 (b i).val).mpr ⟨i,by simp⟩
    have h : ((b i)⁻¹).val ∈ DoubleCoset.doubleCoset g⁻¹ K K := inv K ht
    simp_rw [e]
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,card hc _ h]
    field_simp [pos]
  simp_rw [← hcol,← hrow]
  exact Finset.sum_comm
