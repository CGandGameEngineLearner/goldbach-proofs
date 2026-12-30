import Mathlib

private theorem sphericalAverage {H L V : Type} [Group H] [Group L]
    [TopologicalSpace L] [CompactSpace L] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ H V) (f : L →* H)
    (hs : ∀ z : V, IsLocallyConstant (fun k => ρ (f k) z))
    (x y : V) (hy : y ≠ 0) (hfix : ∀ k, ρ (f k) y = y)
    (hspan : y ∈ Submodule.span ℂ (Set.range (fun g => ρ g x))) :
    ∃ (g : H) (A : V →ₗ[ℂ] V), A (ρ g x) ≠ 0 ∧
      (∀ k, ρ (f k) (A (ρ g x)) = A (ρ g x)) ∧
      (∀ b : H, (∀ k, b * f k = f k * b) → ∀ z, ρ b (A z) = A (ρ b z)) := by
  classical
  obtain ⟨T, hT, hyT⟩ := Submodule.mem_span_finite_of_mem_span hspan
  let F : LocallyConstant L (↥T → V) :=
    LocallyConstant.unflip fun t => ⟨_, hs t.val⟩
  let O := Set.range F
  letI : Fintype ↥O := F.range_finite.fintype
  letI : Nonempty ↥O := ⟨⟨F 1, 1, rfl⟩⟩
  choose r hr using (fun u : ↥O => (show ∃ k, F k = u.val from u.property))
  let A : V →ₗ[ℂ] V := ∑ u : ↥O, ρ (f (r u))
  have hA (z : V) : A z = ∑ u : ↥O, ρ (f (r u)) z := by
    simp only [A, LinearMap.sum_apply]
  have hyA : A y ≠ 0 := by
    rw [hA]
    simp only [hfix, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
    exact smul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hy
  obtain ⟨z, hz, hne⟩ : ∃ z ∈ (T : Set V), A z ≠ 0 := by
    by_contra! h
    have hl : Submodule.span ℂ (T : Set V) ≤ LinearMap.ker A :=
      Submodule.span_le.mpr fun w hw => LinearMap.mem_ker.mpr (h w hw)
    exact hyA (LinearMap.mem_ker.mp (hl hyT))
  obtain ⟨g, rfl⟩ := hT hz
  refine ⟨g, A, hne, ?_, ?_⟩
  · intro k
    let p (a : L) (u : ↥O) : ↥O := ⟨F (a * r u), _, rfl⟩
    have hp (a : L) (u : ↥O) (t : ↥T) : (p a u).val t = ρ (f a) (u.val t) := by
      change ρ (f (a * r u)) t.val = _
      rw [map_mul, map_mul, Module.End.mul_apply, ← hr u]
      rfl
    have hi (a : L) (u : ↥O) : p a⁻¹ (p a u) = u := by
      apply Subtype.ext
      funext t
      rw [hp, hp, map_inv, Representation.inv_self_apply]
    let e : ↥O ≃ ↥O := ⟨p k, p k⁻¹, hi k, fun u => by simpa using hi k⁻¹ u⟩
    rw [hA, map_sum]
    refine Eq.trans (Finset.sum_congr rfl ?_) (Equiv.sum_comp e (fun u => ρ (f (r u)) (ρ g x)))
    intro u _
    let t : ↥T := ⟨ρ g x, hz⟩
    change ρ (f k) (F (r u) t) = F (r (p k u)) t
    rw [hr, hr, hp]
  · intro b hb z
    rw [hA, hA, map_sum]
    apply Finset.sum_congr rfl
    intro u _
    simp only [← Module.End.mul_apply, ← map_mul, hb]

set_option maxHeartbeats 400000 in
theorem Conjectures.LanglandsBridges.RestrictedProductSimultaneousSphericalVector : (by
  classical
  exact
    ∀ (I : Type) (G : I → Type) [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
      [∀ i, IsTopologicalGroup (G i)] (K : ∀ i, Subgroup (G i)) (U : Set I)
      (V : Type) [AddCommGroup V] [Module ℂ V] [Nontrivial V]
      (ρ : Representation ℂ (RestrictedProduct G (fun i => (K i : Set (G i))) Filter.cofinite) V),
      (∀ i, IsOpen (K i : Set (G i)) ∧ IsCompact (K i : Set (G i))) →
      (∀ x : V, IsLocallyConstant (fun a => ρ a x)) →
      (∀ x : V, x ≠ 0 → Submodule.span ℂ (Set.range (fun a => ρ a x)) = ⊤) →
      Iff (∀ i ∈ U, ∃ x : V, x ≠ 0 ∧ ∀ k ∈ K i, ρ (RestrictedProduct.mulSingle K i k) x = x)
        (∃ x : V, x ≠ 0 ∧ ∀ a : RestrictedProduct G (fun i => (K i : Set (G i))) Filter.cofinite,
          (∀ i ∈ U, a i ∈ K i) → (∀ i ∉ U, a i = 1) → ρ a x = x)) := by
  classical
  intro I G gg gt gtg K U V va vm vn ρ hK hs hirr
  let H := RestrictedProduct G (fun i => (K i : Set (G i))) Filter.cofinite
  let E : (∀ i, K i) → H :=
    RestrictedProduct.structureMap G (fun i => (K i : Set (G i))) Filter.cofinite
  have hE : Continuous E := RestrictedProduct.isEmbedding_structureMap.continuous
  have E1 : E 1 = 1 := rfl
  let s (i : I) (z : G i) : H := RestrictedProduct.mulSingle K i z
  have ss (i : I) (z : G i) : s i z i = z := RestrictedProduct.mulSingle_eq_same K i z
  have sn (i j : I) (z : G i) (h : j ≠ i) : s i z j = 1 :=
    RestrictedProduct.mulSingle_eq_of_ne K z h
  constructor
  · intro hloc
    let P (F : Finset I) := ∃ x : V, x ≠ 0 ∧ ∀ a : H, (∀ j, a j ∈ K j) →
      (∀ j, j ∉ U ∨ j ∈ F → a j = 1) → ρ a x = x
    obtain ⟨F, hF⟩ : ∃ F, P F := by
      obtain ⟨x, hx⟩ := exists_ne (0 : V)
      have hl := ((hs x).comp_continuous hE).eventually_eq 1
      change {u : (∀ j, K j) | ρ (E u) x = ρ (E 1) x} ∈ nhds (1 : ∀ j, K j) at hl
      rw [E1, map_one, nhds_pi] at hl
      obtain ⟨F, t, ht, hsub⟩ := Filter.mem_pi'.mp hl
      refine ⟨F, x, hx, ?_⟩
      intro a ha ha'
      apply hsub (a := fun j => ⟨a j, ha j⟩)
      intro j hj
      have he : (⟨a j, ha j⟩ : K j) = (1 : ∀ j, K j) j :=
        Subtype.ext (ha' j (Or.inr hj))
      change (⟨a j, ha j⟩ : K j) ∈ t j
      rw [he]
      exact mem_of_mem_nhds (ht j)
    have reduceF : ∀ T : Finset I, P T → P ∅ := by
      intro T
      induction T using Finset.induction_on with
      | empty => exact id
      | @insert i T hi ih =>
        rintro ⟨x, hx, hfix⟩
        apply ih
        by_cases hu : i ∈ U
        · obtain ⟨y, hy, hyf⟩ := hloc i hu
          letI : CompactSpace (K i) := isCompact_iff_compactSpace.mp (hK i).2
          let f : K i →* H := (RestrictedProduct.mulSingleMonoidHom K i).comp (K i).subtype
          have hf : Continuous f := by
            have he : (⇑f) = E ∘ (fun x : K i => (Pi.mulSingle i x : ∀ j, K j)) := by
              funext k
              apply RestrictedProduct.ext
              intro j
              change s i k.val j = ((Pi.mulSingle i k : ∀ j, K j) j).val
              by_cases hj : j = i
              · subst j
                rw [ss, Pi.mulSingle_eq_same]
              · rw [sn _ _ _ hj, Pi.mulSingle_eq_of_ne hj]
                rfl
            rw [he]
            exact hE.comp (continuous_mulSingle (A := fun j => ↥(K j)) i)
          have hspan : y ∈ Submodule.span ℂ (Set.range (fun a => ρ a x)) := by
            rw [hirr x hx]
            exact Submodule.mem_top
          obtain ⟨g, A, hne, hnew, hcomm⟩ :=
            sphericalAverage ρ f (fun z => (hs z).comp_continuous hf)
              x y hy (fun k => hyf k.val k.property) hspan
          have central (b : H) (hb : b i = 1) (z : G i) : b * s i z = s i z * b := by
            apply RestrictedProduct.ext
            intro j
            change b j * s i z j = s i z j * b j
            by_cases hj : j = i
            · subst j
              rw [hb, one_mul, mul_one]
            · rw [sn _ _ _ hj, one_mul, mul_one]
          have exchange (b : H) (hb : b i = 1) (z : G i) (v : V) :
              ρ b (ρ (s i z) v) = ρ (s i z) (ρ b v) := by
            rw [← Module.End.mul_apply, ← map_mul, central b hb, map_mul, Module.End.mul_apply]
          let w := A (ρ (s i (g i)) x)
          let b : H := g * (s i (g i))⁻¹
          have hbi : b i = 1 := by
            change g i * (s i (g i) i)⁻¹ = 1
            rw [ss, mul_inv_cancel]
          have hw : ρ b w = A (ρ g x) := by
            unfold w
            rw [hcomm b (fun k => central b hbi k.val)]
            apply congrArg A
            rw [← Module.End.mul_apply, ← map_mul]
            simp [b]
          have hwk (k : K i) : ρ (s i k.val) w = w := by
            have hh := hnew k
            rw [← hw] at hh
            change ρ (s i k.val) (ρ b w) = ρ b w at hh
            rw [← exchange b hbi] at hh
            simpa using congrArg (ρ b⁻¹) hh
          refine ⟨w, fun he => hne (by rw [← hw, he, map_zero]), ?_⟩
          intro a ha ha'
          let c : H := a * (s i (a i))⁻¹
          have hc (j : I) : c j = a j * (s i (a i) j)⁻¹ := rfl
          have hci : c i = 1 := by rw [hc, ss, mul_inv_cancel]
          have hcx : ρ c x = x := by
            apply hfix
            · intro j
              by_cases hj : j = i
              · subst j
                rw [hci]
                exact (K i).one_mem
              · rw [hc, sn i j _ hj, inv_one, mul_one]
                exact ha j
            · intro j hj
              by_cases he : j = i
              · subst j
                exact hci
              · rw [hc, sn i j _ he, inv_one, mul_one]
                exact ha' j (hj.imp_right fun h => (Finset.mem_insert.mp h).resolve_left he)
          have hcw : ρ c w = w := by
            unfold w
            rw [hcomm c (fun k => central c hci k.val), exchange c hci, hcx]
          have eq : c * s i (a i) = a := by simp [c]
          calc
            ρ a w = ρ (c * s i (a i)) w := by rw [eq]
            _ = ρ c (ρ (s i (a i)) w) := by rw [map_mul, Module.End.mul_apply]
            _ = w := by
              have ht : ρ (s i (a i)) w = w := hwk ⟨a i, ha i⟩
              rw [ht, hcw]
        · refine ⟨x, hx, ?_⟩
          intro a ha ha'
          apply hfix a ha
          intro j hj
          apply ha' j
          simp only [Finset.mem_insert] at hj
          rcases hj with h | rfl | h
          · exact Or.inl h
          · exact Or.inl hu
          · exact Or.inr h
    obtain ⟨x, hx, h⟩ := reduceF F hF
    refine ⟨x, hx, ?_⟩
    intro a ha ha'
    apply h a
    · intro i
      by_cases hi : i ∈ U
      · exact ha i hi
      · rw [ha' i hi]
        exact (K i).one_mem
    · intro i hi
      exact ha' i (hi.resolve_right (Finset.notMem_empty _))
  · rintro ⟨x, hx, h⟩ i hi
    refine ⟨x, hx, ?_⟩
    intro k hk
    apply h
    · intro j hj
      by_cases he : j = i
      · subst j
        rw [RestrictedProduct.mulSingle_eq_same]
        exact hk
      · rw [RestrictedProduct.mulSingle_eq_of_ne K k he]
        exact (K j).one_mem
    · intro j hj
      exact sn i j k (fun e => hj (e.symm ▸ hi))

