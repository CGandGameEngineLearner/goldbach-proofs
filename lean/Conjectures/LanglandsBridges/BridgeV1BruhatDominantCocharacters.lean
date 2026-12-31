import Mathlib

private theorem bruRegular {Λ R : Type} [AddCommGroup Λ] [Fintype R] (root : R → Λ →+ ℤ)
    (hp : ∀ r, ∃ m, 0 < root r m) : ∃ m, ∀ r, root r m ≠ 0 := by
  classical
  have aux (S : Finset R) : ∃ x, ∀ r ∈ S, root r x ≠ 0 := by
    induction S using Finset.induction_on with
    | empty => exact ⟨0,by simp⟩
    | @insert r S _ ih =>
      obtain ⟨x,hx⟩ := ih
      by_cases hr : root r x = 0
      · obtain ⟨y,hy⟩ := hp r
        let bad := fun a => {n : ℤ | root a (y + n • x) = 0}
        have hf (a : R) (ha : a ∈ S) : (bad a).Finite := by
          apply Set.Subsingleton.finite
          intro n hn m hm
          change root a (y + n • x) = 0 at hn
          change root a (y + m • x) = 0 at hm
          rw [map_add,map_zsmul,smul_eq_mul] at hn hm
          exact mul_right_cancel₀ (hx a ha) (add_left_cancel (hn.trans hm.symm))
        obtain ⟨n,hn⟩ := (S.finite_toSet.biUnion (t := bad) hf).exists_notMem
        refine ⟨y+n • x,fun a ha => ?_⟩
        rcases Finset.mem_insert.mp ha with rfl|ha
        · simpa [hr] using hy.ne'
        exact fun he => hn (Set.mem_biUnion ha he)
      exact ⟨x,fun a ha => (Finset.mem_insert.mp ha).elim (fun h => h.symm ▸ hr) (hx a)⟩
  simpa using aux Finset.univ

private theorem bruDom : (by
  classical
  exact
    ∀ (H Δ Λ W I R : Type) [Group H] [Group Δ] [AddCommGroup Λ] [Group W] [Fintype W]
      [Fintype R] (α : Δ →* MulAut H) (σ : W →* Equiv.Perm Λ)
      (T : Λ → ℂˣ →* H) (n : ℕ) (ρ : H →* (Matrix (Fin n) (Fin n) ℂ)ˣ)
      (wt : Fin n → Λ →+ ℤ) (root : R → Λ →+ ℤ) (simple : I → R) (s : I → W),
      let alg := fun a : ℂˣ →* H =>
        ∃ (J : Type) (_ : Fintype J) (d : J → ℤ) (C : J → Matrix (Fin n) (Fin n) ℂ),
          Function.Injective d ∧ ∀ t, (ρ (a t)).val = ∑ j, ((t ^ d j : ℂˣ) : ℂ) • C j
      let dom := fun m => ∀ r, 0 ≤ root r m
      let upper := fun x : H => ∀ i j, j < i → (ρ x).val i j = 0
      (∀ a, alg a → ∃ g : H, ∃ m : Λ, ∀ t, T m t = g * a t * g⁻¹) →
      (∀ m t i j, (ρ (T m t)).val i j =
        if i = j then ((t ^ wt i m : ℂˣ) : ℂ) else 0) →
      (∀ x y, (∀ i, wt i x = wt i y) → x = y) →
      (∀ w, ∃ g : H, ∀ m t, T (σ w m) t = g * T m t * g⁻¹) →
      (∀ g : H, ∃ u p v : H, ∃ w : W,
        g = u * p * v ∧ upper u ∧ upper u⁻¹ ∧ upper v ∧ upper v⁻¹ ∧
        (∀ i, ∃ j, (ρ p).val i j ≠ 0) ∧
        ∀ i j, (ρ p).val i j ≠ 0 → ∀ m, wt i (σ w m) = wt j m) →
      (∀ m, (∀ i, 0 ≤ root (simple i) m) → dom m) →
      (∀ r, ∃ m, 0 < root r m) →
      (∀ i, (∀ m, root (simple i) (σ (s i) m) = -root (simple i) m) ∧
        (∀ m, root (simple i) m = 0 → σ (s i) m = m) ∧
        ∃ e : Equiv.Perm R, e (simple i) = simple i ∧
          ∀ r, r ≠ simple i → ∀ m, root r (σ (s i) m) = root (e r) m) →
      (∀ w, (∀ m, σ w m = m) ∨ ∃ i r, ∀ m, root (simple i) (σ w m) = -root r m) →
      (∀ δ m, ∃ l, T l = (α δ).toMonoidHom.comp (T m) ∧
        ∃ e : Equiv.Perm R, ∀ r, root r l = root (e r) m) →
      let _chamber := {a : ℂˣ →* H | ∃ m, dom m ∧ a = T m}
      (∀ m, ∃! l, dom l ∧ ∃ w, l = σ w m)) := by
  classical
  intro H Δ Λ W I R _ _ _ _ _ _ α σ T n ρ wt root simple s alg dom upper _ _ _ _ _ hd hp hs hw _ chamber
  let height := fun x => ∑ r, root r x
  let reg := fun x => ∀ r, root r x ≠ 0
  have rise (i : I) (x : Λ) (hx : root (simple i) x < 0) :
      height x < height (σ (s i) x) := by
    obtain ⟨e,he,hh⟩ := (hs i).2.2
    unfold height
    rw [← Equiv.sum_comp e (fun r => root r x)]
    have hn : root (e (simple i)) x < root (simple i) (σ (s i) x) := by
      rw [he,(hs i).1]
      omega
    refine Finset.sum_lt_sum ?_ ⟨simple i,Finset.mem_univ _,hn⟩
    intro r _
    by_cases h : r = simple i
    · subst r; exact hn.le
    exact (hh r h x).symm.le
  have preserve (i : I) (x : Λ) (hx : reg x) : reg (σ (s i) x) := by
    obtain ⟨e,_,hh⟩ := (hs i).2.2
    intro r
    by_cases h : r = simple i
    · rw [h,(hs i).1]
      exact neg_ne_zero.mpr (hx _)
    rw [hh r h]
    exact hx _
  have act (w v : W) (x : Λ) : σ (w*v) x = σ w (σ v x) := by rw [map_mul]; rfl
  have ex (x : Λ) : ∃ w, dom (σ w x) ∧ (reg x → reg (σ w x)) := by
    let F := Finset.univ.filter (fun w => reg x → reg (σ w x))
    have hf : F.Nonempty := ⟨1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp⟩⟩
    obtain ⟨w,hw,hm⟩ := Finset.exists_max_image F (fun v => height (σ v x)) hf
    have hr := (Finset.mem_filter.mp hw).2
    refine ⟨w,hd _ (fun i => ?_),hr⟩
    by_contra! h
    have mem : s i * w ∈ F := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun hx => ?_⟩
      rw [act]
      exact preserve i _ (hr hx)
    have hle := hm _ mem
    rw [act] at hle
    exact (rise i _ h).not_ge hle
  obtain ⟨v,hv⟩ := bruRegular root hp
  obtain ⟨w,hdom,hr⟩ := ex v
  let z := σ w v
  have hz (r : R) : 0 < root r z := lt_of_le_of_ne (hdom r) (hr hv r).symm
  intro m
  obtain ⟨u,hu,_⟩ := ex m
  refine ⟨σ u m,⟨hu,u,rfl⟩,?_⟩
  rintro _ ⟨hdv,b,rfl⟩
  let S := Finset.univ.filter (fun a => σ a m = σ b m)
  let F := Finset.univ.filter (fun a => σ a (σ u m) = σ b m)
  have hf : F.Nonempty := by
    refine ⟨b*u⁻¹,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    rw [← act,inv_mul_cancel_right]
  obtain ⟨a,ha,hmax⟩ := Finset.exists_max_image F (fun a => height (σ a z)) hf
  have hae := (Finset.mem_filter.mp ha).2
  rcases hw a with hid | ⟨i,r,hneg⟩
  · exact hae.symm.trans (hid _)
  have hzero : root (simple i) (σ b m) = 0 := by
    have eq := hneg (σ u m)
    rw [hae] at eq
    have := hdv (simple i)
    have := hu r
    omega
  have hm : s i * a ∈ F := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rw [act,hae,(hs i).2.1 _ hzero]
  have hle := hmax _ hm
  rw [act] at hle
  exact False.elim ((rise i _ (by rw [hneg]; exact neg_lt_zero.mpr (hz r))).not_ge hle)

private theorem bruWt : (by
  classical
  exact
    ∀ (H Δ Λ W I R : Type) [Group H] [Group Δ] [AddCommGroup Λ] [Group W] [Fintype W]
      [Fintype R] (α : Δ →* MulAut H) (σ : W →* Equiv.Perm Λ)
      (T : Λ → ℂˣ →* H) (n : ℕ) (ρ : H →* (Matrix (Fin n) (Fin n) ℂ)ˣ)
      (wt : Fin n → Λ →+ ℤ) (root : R → Λ →+ ℤ) (simple : I → R) (s : I → W),
      let alg := fun a : ℂˣ →* H =>
        ∃ (J : Type) (_ : Fintype J) (d : J → ℤ) (C : J → Matrix (Fin n) (Fin n) ℂ),
          Function.Injective d ∧ ∀ t, (ρ (a t)).val = ∑ j, ((t ^ d j : ℂˣ) : ℂ) • C j
      let dom := fun m => ∀ r, 0 ≤ root r m
      let upper := fun x : H => ∀ i j, j < i → (ρ x).val i j = 0
      (∀ a, alg a → ∃ g : H, ∃ m : Λ, ∀ t, T m t = g * a t * g⁻¹) →
      (∀ m t i j, (ρ (T m t)).val i j =
        if i = j then ((t ^ wt i m : ℂˣ) : ℂ) else 0) →
      (∀ x y, (∀ i, wt i x = wt i y) → x = y) →
      (∀ w, ∃ g : H, ∀ m t, T (σ w m) t = g * T m t * g⁻¹) →
      (∀ g : H, ∃ u p v : H, ∃ w : W,
        g = u * p * v ∧ upper u ∧ upper u⁻¹ ∧ upper v ∧ upper v⁻¹ ∧
        (∀ i, ∃ j, (ρ p).val i j ≠ 0) ∧
        ∀ i j, (ρ p).val i j ≠ 0 → ∀ m, wt i (σ w m) = wt j m) →
      (∀ m, (∀ i, 0 ≤ root (simple i) m) → dom m) →
      (∀ r, ∃ m, 0 < root r m) →
      (∀ i, (∀ m, root (simple i) (σ (s i) m) = -root (simple i) m) ∧
        (∀ m, root (simple i) m = 0 → σ (s i) m = m) ∧
        ∃ e : Equiv.Perm R, e (simple i) = simple i ∧
          ∀ r, r ≠ simple i → ∀ m, root r (σ (s i) m) = root (e r) m) →
      (∀ w, (∀ m, σ w m = m) ∨ ∃ i r, ∀ m, root (simple i) (σ w m) = -root r m) →
      (∀ δ m, ∃ l, T l = (α δ).toMonoidHom.comp (T m) ∧
        ∃ e : Equiv.Perm R, ∀ r, root r l = root (e r) m) →
      let chamber := {a : ℂˣ →* H | ∃ m, dom m ∧ a = T m}
      (∀ x y, (∃ g : H, ∀ t, T x t * g = g * T y t) ↔ ∃ w, x = σ w y)) := by
  classical
  intro H Δ Λ W I R _ _ _ _ _ _ α σ T n ρ wt root simple s alg dom upper
    _ ht hinj hw hdec _ _ _ _ _ chamber x y
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨u, p, v, w, rfl, hu, hu', hv, hv', hn, hp⟩ := hdec g
    let t := Units.mk0 (2 : ℂ) (by norm_num)
    have hup (b c : H) (hb : upper b) (hc : upper c) : upper (b*c) := by
      intro i j h
      rw [map_mul, Units.val_mul, Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro l _
      by_cases hl : l < i
      · rw [hb _ _ hl, zero_mul]
      · rw [hc _ _ (show j < l by omega), mul_zero]
    have hd (b c : H) (hb : upper b) (hc : upper c) (i : Fin n) :
        (ρ (b*c)).val i i = (ρ b).val i i * (ρ c).val i i := by
      rw [map_mul, Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
      intro l _ h
      rcases lt_or_gt_of_ne h with h | h
      · rw [hb _ _ h, zero_mul]
      · rw [hc _ _ h, mul_zero]
    have huT (m : Λ) : upper (T m t) := by
      intro i j h
      rw [ht, ite_eq_right h.ne']
    have hdiag (b c : H) (hb : upper b) (hc : upper c) (hbc : b*c = 1) (m : Λ) (i : Fin n) :
        (ρ (b * T m t * c)).val i i = (t : ℂ) ^ wt i m := by
      have h1 := hd b c hb hc i
      rw [hbc, map_one, Units.val_one, Matrix.one_apply_eq] at h1
      rw [hd _ _ (hup _ _ hb (huT m)) hc, hd _ _ hb (huT m), ht, ite_eq_left rfl,
        Units.val_zpow_eq_zpow_val, mul_right_comm, ← h1, one_mul]
    let a := u⁻¹ * T x t * u
    let b := v * T y t * v⁻¹
    have ha : upper a := hup _ _ (hup _ _ hu' (huT x)) hu
    have hb : upper b := hup _ _ (hup _ _ hv (huT y)) hv'
    have he : a * p = p * b := by
      unfold a b
      calc
        _ = u⁻¹ * (T x t * (u * p * v)) * v⁻¹ := by group
        _ = _ := by rw [hg t]; group
    refine ⟨w, hinj _ _ ?_⟩
    intro i
    let S := Finset.univ.filter fun l => wt l = wt i
    have his : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    obtain ⟨l, hl, hmax⟩ := S.exists_max_image id ⟨i, his⟩
    have hli := (Finset.mem_filter.mp hl).2
    let U := Finset.univ.filter fun j => (ρ p).val l j ≠ 0
    obtain ⟨j₀, hj₀⟩ := hn l
    obtain ⟨j, hj, hmin⟩ := U.exists_min_image id
      ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩⟩
    have hj' := (Finset.mem_filter.mp hj).2
    have he' := congrArg (fun g => (ρ g).val l j) he
    simp only [map_mul, Units.val_mul, Matrix.mul_apply] at he'
    have h1 (k : Fin n) (_ : k ∈ Finset.univ) (hk : k ≠ l) :
        (ρ a).val l k * (ρ p).val k j = 0 := by
      by_cases h : (ρ p).val k j = 0
      · rw [h, mul_zero]
      have hki : wt k = wt i := by
        rw [← hli]
        apply AddMonoidHom.ext
        intro z
        obtain ⟨m, rfl⟩ := (σ w).surjective z
        rw [hp k j h, hp l j hj']
      have hkl : k ≤ l := hmax k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hki⟩)
      rw [ha _ _ (lt_of_le_of_ne hkl hk), zero_mul]
    have h2 (k : Fin n) (_ : k ∈ Finset.univ) (hk : k ≠ j) :
        (ρ p).val l k * (ρ b).val k j = 0 := by
      by_cases h : (ρ p).val l k = 0
      · rw [h, zero_mul]
      have hjk : j ≤ k := hmin k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      rw [hb _ _ (lt_of_le_of_ne hjk (Ne.symm hk)), mul_zero]
    rw [Finset.sum_eq_single_of_mem l (Finset.mem_univ _) h1,
      Finset.sum_eq_single_of_mem j (Finset.mem_univ _) h2, mul_comm] at he'
    have hh := mul_left_cancel₀ hj' he'
    unfold a b at hh
    rw [hdiag _ _ hu' hu (inv_mul_cancel _) x l, hdiag _ _ hv hv' (mul_inv_cancel _) y j] at hh
    have heq := congrArg norm hh
    rw [norm_zpow, norm_zpow] at heq
    have ht' : 1 < ‖(t : ℂ)‖ := by change 1 < ‖(2 : ℂ)‖; norm_num
    rw [← hli, hp l j hj']
    exact (zpow_right_strictMono₀ ht').injective heq
  · rintro ⟨w, rfl⟩
    obtain ⟨g, hg⟩ := hw w
    exact ⟨g, fun t => by rw [hg]; group⟩



theorem Conjectures.LanglandsBridges.BridgeV1BruhatDominantCocharacters : (by
  classical
  exact
    ∀ (H Δ Λ W I R : Type) [Group H] [Group Δ] [AddCommGroup Λ] [Group W] [Fintype W]
      [Fintype R] (α : Δ →* MulAut H) (σ : W →* Equiv.Perm Λ)
      (T : Λ → ℂˣ →* H) (n : ℕ) (ρ : H →* (Matrix (Fin n) (Fin n) ℂ)ˣ)
      (wt : Fin n → Λ →+ ℤ) (root : R → Λ →+ ℤ) (simple : I → R) (s : I → W),
      let alg := fun a : ℂˣ →* H =>
        ∃ (J : Type) (_ : Fintype J) (d : J → ℤ) (C : J → Matrix (Fin n) (Fin n) ℂ),
          Function.Injective d ∧ ∀ t, (ρ (a t)).val = ∑ j, ((t ^ d j : ℂˣ) : ℂ) • C j
      let dom := fun m => ∀ r, 0 ≤ root r m
      let upper := fun x : H => ∀ i j, j < i → (ρ x).val i j = 0
      (∀ a, alg a → ∃ g : H, ∃ m : Λ, ∀ t, T m t = g * a t * g⁻¹) →
      (∀ m t i j, (ρ (T m t)).val i j =
        if i = j then ((t ^ wt i m : ℂˣ) : ℂ) else 0) →
      (∀ x y, (∀ i, wt i x = wt i y) → x = y) →
      (∀ w, ∃ g : H, ∀ m t, T (σ w m) t = g * T m t * g⁻¹) →
      (∀ g : H, ∃ u p v : H, ∃ w : W,
        g = u * p * v ∧ upper u ∧ upper u⁻¹ ∧ upper v ∧ upper v⁻¹ ∧
        (∀ i, ∃ j, (ρ p).val i j ≠ 0) ∧
        ∀ i j, (ρ p).val i j ≠ 0 → ∀ m, wt i (σ w m) = wt j m) →
      (∀ m, (∀ i, 0 ≤ root (simple i) m) → dom m) →
      (∀ r, ∃ m, 0 < root r m) →
      (∀ i, (∀ m, root (simple i) (σ (s i) m) = -root (simple i) m) ∧
        (∀ m, root (simple i) m = 0 → σ (s i) m = m) ∧
        ∃ e : Equiv.Perm R, e (simple i) = simple i ∧
          ∀ r, r ≠ simple i → ∀ m, root r (σ (s i) m) = root (e r) m) →
      (∀ w, (∀ m, σ w m = m) ∨ ∃ i r, ∀ m, root (simple i) (σ w m) = -root r m) →
      (∀ δ m, ∃ l, T l = (α δ).toMonoidHom.comp (T m) ∧
        ∃ e : Equiv.Perm R, ∀ r, root r l = root (e r) m) →
      let chamber := {a : ℂˣ →* H | ∃ m, dom m ∧ a = T m}
      (∀ m, ∃! l, dom l ∧ ∃ w, l = σ w m) ∧
      (∀ x y, (∃ g : H, ∀ t, T x t * g = g * T y t) ↔ ∃ w, x = σ w y) ∧
      (∀ a, alg a → ∃ g : H, ∃ b ∈ chamber, ∀ t, b t = g * a t * g⁻¹) ∧
      (∀ b ∈ chamber, ∀ δ, (α δ).toMonoidHom.comp b ∈ chamber) ∧
      (∀ a ∈ chamber, ∀ b ∈ chamber, ∀ g : H, (∀ t, a t * g = g * b t) → a = b)) := by
  classical
  intro H Δ Λ W I R _ _ _ _ _ _ α σ T n ρ wt root simple s alg dom upper halg hT hinj hrep hbr hdom hp hs hneg ha chamber
  have h1 := bruDom H Δ Λ W I R α σ T n ρ wt root simple s halg hT hinj hrep hbr hdom hp hs hneg ha
  have h2 := bruWt H Δ Λ W I R α σ T n ρ wt root simple s halg hT hinj hrep hbr hdom hp hs hneg ha
  refine ⟨h1,h2,?_,?_,?_⟩
  · intro a aa
    obtain ⟨g,m,hm⟩ := halg a aa
    obtain ⟨l,⟨hl,w,hw⟩,_⟩ := h1 m
    obtain ⟨u,hu⟩ := hrep w
    refine ⟨u * g, T l, ⟨l,hl,rfl⟩,fun t => ?_⟩
    rw [hw,hu,hm,mul_inv_rev]
    simp only [mul_assoc]
  · rintro _ ⟨m,hm,rfl⟩ δ
    obtain ⟨l,eq,e,he⟩ := ha δ m
    refine ⟨l,fun r => ?_,eq.symm⟩
    rw [he]
    exact hm _
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ g hg
    have ho := (h2 x y).mp ⟨g,hg⟩
    have hid : y = σ 1 y := by simp
    exact congrArg T ((h1 y).unique ⟨hx,ho⟩ ⟨hy,1,hid⟩)
