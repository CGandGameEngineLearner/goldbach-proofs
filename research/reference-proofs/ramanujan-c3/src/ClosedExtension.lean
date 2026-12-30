import GlobalBlocks
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Integration
variable {W V : Type} [Group W] [TopologicalSpace W] [AddCommGroup V] [Module ℂ V]
  (B : DualFrame W V)

theorem closed_extension : RelativelyClosed B.G := by
  classical
  intro u hu
  by_contra hn
  let _ := B.groupDelta
  have := B.finiteDelta
  let I := B.proj.range
  have : Finite I := Finite.of_injective (fun a : I => a.val) Subtype.val_injective
  let _ := Fintype.ofFinite I
  choose r hr using fun a : I => show ∃ b : B.G, B.proj b = a.val from a.property
  have exists_test (a : I) : ∃ p : MatrixTest V, Vanishes B.J p ∧
      test p ((r a).val⁻¹ * u).val ≠ 0 := by
    by_contra! h
    have he := B.sub (B.closed _ h)
    exact hn (by simpa using B.G.mul_mem (r a).property he)
  choose f hf ef using exists_test
  let g (a : I) : MatrixTest V :=
    MvPolynomial.rename (fun l : End ℂ V →ₗ[ℂ] ℂ =>
      l.comp (LinearMap.mulLeft ℂ ((r a).val⁻¹).val)) (f a)
  have eval (a : I) (v : (End ℂ V)ˣ) :
      test (g a) v.val = test (f a) ((r a).val⁻¹ * v).val := by
    unfold test g
    rw [MvPolynomial.eval_rename]
    rfl
  have hprod (v : (End ℂ V)ˣ) : test (∏ a, g a) v.val = ∏ a, test (g a) v.val :=
    map_prod _ _ _
  have vanish : Vanishes B.G (∏ a, g a) := by
    intro v hv
    let b : B.G := ⟨v,hv⟩
    let a : I := B.proj.rangeRestrict b
    rw [hprod]
    apply Finset.prod_eq_zero (Finset.mem_univ a)
    rw [eval]
    apply hf
    exact (B.kernel ((r a)⁻¹ * b)).mp (by rw [map_mul,map_inv,hr];exact inv_mul_cancel _)
  have h := hu _ vanish
  rw [hprod] at h
  exact Finset.prod_ne_zero_iff.mpr (fun a _ => (eval a u).symm ▸ ef a) h

theorem finite_sl_trivial {H : Type} [Group H] [Finite H] (φ : SL →* H) (s : SL) :
    φ s = 1 := by
  apply Matrix.SL2.transvection_induction (fun a => φ a = 1) _ _ s
  · intro i j h c
    let t : ℂ → SL := Matrix.SpecialLinearGroup.transvection h
    have hp (x : ℂ) (n : ℕ) : t x ^ n = t (n*x) := by
      induction n with
      | zero =>
        rw [pow_zero]
        apply Subtype.ext
        simp [t]
      | succ n ih =>
        rw [pow_succ,ih,Nat.cast_succ,add_mul,one_mul]
        apply Subtype.ext
        exact Matrix.transvection_mul_transvection_same i j h _ _
    have hn : (Nat.card H : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
    have e := pow_card_eq_one' (x := φ (t (c / Nat.card H)))
    rw [← map_pow,hp,mul_div_cancel₀ _ hn] at e
    exact e
  · intro a b ha hb
    rw [map_mul,ha,hb,one_mul]

theorem in_neutral (φ : W × SL →* B.G) (s : SL) : (φ (1,s)).val ∈ B.J := by
  let _ := B.groupDelta
  have := B.finiteDelta
  exact (B.kernel _).mp (finite_sl_trivial (B.proj.comp (φ.comp (MonoidHom.inr W SL))) s)
