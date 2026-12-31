import Mathlib
private theorem noBinaryWeightTwo {A : Type} [AddCommGroup A] [Fintype A]
    (hn : 8 ∣ Fintype.card A) (f : A → Fin 12 → ZMod 2)
    (ha : ∀ x y i, f (x+y) i = f x i + f y i)
    (h0 : f 0 = 0)
    (hw : ∀ x, x ≠ 0 → (Finset.univ.filter fun i => f x i ≠ 0).card = 2) : False := by
  classical
  let b := fun x i => if f x i ≠ 0 then (1:ℕ) else 0
  have col (i) : 4 ∣ ∑ x, b x i := by
    by_cases h : ∃ y, f y i ≠ 0
    · obtain ⟨y,hy⟩ := h
      have flip : ∀ c d : ZMod 2, d ≠ 0 →
          (if c ≠ 0 then (1:ℕ) else 0) + (if c+d ≠ 0 then 1 else 0) = 1 := by decide
      have e : (∑ x, b x i) + (∑ x, b x i) = Fintype.card A := by
        conv_lhs => rhs; rw [← Equiv.sum_comp (Equiv.addRight y) (fun x => b x i)]
        rw [← Finset.sum_add_distrib]
        simp only [Equiv.coe_addRight,b,ha,flip _ _ hy]
        simp
      omega
    · push Not at h
      simp [b,h]
  have row (x) : (∑ i, b x i) = if x = 0 then 0 else 2 := by
    by_cases h : x = 0
    · simp [h,b,h0]
    · simp only [b,Finset.sum_boole,Nat.cast_id,hw x h,h,↓reduceIte]
  have he : 4 ∣ ∑ x, ∑ i, b x i := by
    rw [Finset.sum_comm]
    exact Finset.dvd_sum (fun i _ => col i)
  simp_rw [row] at he
  have e : (∑ x : A, if x = 0 then (0:ℕ) else 2) + 2 = Fintype.card A * 2 := by
    calc
      _ = ∑ x : A, ((if x = 0 then (0:ℕ) else 2) + (if x = 0 then 2 else 0)) := by
        rw [Finset.sum_add_distrib];simp
      _ = ∑ _x : A, 2 := Finset.sum_congr rfl fun x _ => by split <;> simp
      _ = _ := by simp
  omega

set_option maxHeartbeats 2000000 in

theorem Conjectures.TriangleLogSaving.Lp05 : (open scoped Classical in
∀ (X : Type) [AddCommGroup X] [Module (ZMod 2) X] (B : Set X) (R : Finset X),
  (∀ r ∈ R, ∃ f : (Fin 14 → ZMod 2) →ₗ[ZMod 2] X,
    ∀ u, u ≠ 0 → f u ∈ B ∧ f u + r ∈ B) →
  ∀ L : ((Fin 12 → ZMod 2) × (Fin 6 → ZMod 2)) →ₗ[ZMod 2] X,
  (∀ u : Fin 12 → ZMod 2, ∀ v : Fin 6 → ZMod 2,
    let w := (Finset.univ.filter fun i => u i ≠ 0).card
    Even w → (4 ≤ w ∨ (u = 0 ∧ v ≠ 0)) →
    ∃ z ∈ Submodule.span (ZMod 2) (↑R : Set X), L (u,v) + z ∈ B) →
  ∀ P : X →ₗ[ZMod 2] (Fin 14 → ZMod 2), ∃ b ∈ B, P b = 0) := by
  classical
  intro X _ _ B R hr L hL P
  by_contra h
  push Not at h
  have hspan : Submodule.span (ZMod 2) (↑R : Set X) ≤ LinearMap.ker P := by
    apply Submodule.span_le.mpr
    intro r hR
    obtain ⟨f,hf⟩ := hr r hR
    have hinj : Function.Injective (P.comp f) := by
      apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro u hu
      by_contra hn
      exact h _ (hf u hn).1 hu
    obtain ⟨u,hu⟩ := (Finite.injective_iff_bijective.mp hinj).2 (-P r)
    change P (f u) = -P r at hu
    by_cases hz : u = 0
    · exact LinearMap.mem_ker.mpr (by simpa [hz] using hu.symm)
    · exact (h _ (hf u hz).2 (by rw [map_add,hu,neg_add_cancel])).elim
  let s : ((Fin 12 → ZMod 2) × (Fin 6 → ZMod 2)) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x => ∑ i, x.1 i
      map_add' := by intros; simp [Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.mul_sum] }
  let T := (P.comp L).prod s
  have hdim : 3 ≤ Module.finrank (ZMod 2) (LinearMap.ker T) := by
    have hm := T.finrank_range_add_finrank_ker
    have hr' := (LinearMap.range T).finrank_le
    simp only [Module.finrank_prod,Module.finrank_self,Module.finrank_pi,Fintype.card_fin] at hm hr'
    omega
  let K := LinearMap.ker T
  let : Fintype K := Fintype.ofFinite K
  have hc : 8 ∣ Fintype.card K := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card]
    exact pow_dvd_pow 2 hdim
  refine noBinaryWeightTwo hc (fun x : K => x.val.1) (fun _ _ _ => rfl) rfl ?_
  intro x hx
  have eq : (P (L x.val), ∑ i, x.val.1 i) = (0, (0 : ZMod 2)) :=
    LinearMap.mem_ker.mp x.property
  obtain ⟨hP,hs⟩ := Prod.mk.inj eq
  let W := Finset.univ.filter fun i => x.val.1 i ≠ 0
  have he : Even W.card := by
    rw [even_iff_two_dvd,← ZMod.natCast_eq_zero_iff]
    unfold W
    rw [← Finset.sum_boole]
    refine Eq.trans ?_ hs
    apply Finset.sum_congr rfl
    intro i _
    exact (show ∀ z : ZMod 2, (if z ≠ 0 then (1 : ZMod 2) else 0) = z by decide) _
  have hn : ¬ (4 ≤ W.card ∨ (x.val.1 = 0 ∧ x.val.2 ≠ 0)) := by
    intro he'
    obtain ⟨z,hz,hb⟩ := hL x.val.1 x.val.2 he he'
    exact h _ hb (by rw [map_add,LinearMap.mem_ker.mp (hspan hz),add_zero]; exact hP)
  have hw : W.card ≠ 0 := by
    intro h0
    have hu : x.val.1 = 0 := by
      funext i
      by_contra hi
      exact (Finset.card_pos.mpr (show W.Nonempty from
        ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩⟩)).ne' h0
    exact hn (.inr ⟨hu,fun hv => hx (Subtype.ext (Prod.ext hu hv))⟩)
  change W.card = 2
  rw [Nat.even_iff] at he
  omega
