import Mathlib

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
theorem Conjectures.Liuxiv.V1Gl2LevelCuspDimension : (∀ (k R : Type) [Field k] [Fintype k] [CommRing R] [Fintype R] [Algebra k R]
    (d : ℕ) (b : Module.Basis (Fin d) k R),
  let M := Matrix (Fin 2) (Fin 2) R
  let G := Matrix.GeneralLinearGroup (Fin 2) R
  let u := fun t : R => (!![1, t; 0, 1] : M)
  let H := fun j : ℕ => Submodule.span k {x : R | ∃ i : Fin d, i.val ≤ j ∧ b i = x}
  ∃ S : Submodule ℂ (ℕ → M → ℂ),
    (∀ f, f ∈ S ↔ ∀ (j : ℕ) (g : M),
      (¬ IsUnit g → f j g = 0) ∧
      (∀ t ∈ H j, f j (u t * g) = f j g) ∧
      (∑ t : R, f j (u t * g)) = 0) ∧
    (∀ f ∈ S, ∀ j, d ≤ j + 1 → f j = 0) ∧
    Module.Finite ℂ S ∧
    Module.finrank ℂ S * Fintype.card R =
      Nat.card G * ∑ j ∈ Finset.range d, (Fintype.card k ^ (d - (j + 1)) - 1)) := by
  classical
  intro k R _ _ _ _ _ d b M G u H
  have hu0 : u 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [u,Matrix.one_apply]
  have hu (r t : R) : u r * u t = u (r+t) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [u,Matrix.mul_apply,Fin.sum_univ_two,add_comm]
  have hunit (t : R) : IsUnit (u t) :=
    ⟨⟨u t,u (-t),by rw [hu,add_neg_cancel,hu0],by rw [hu,neg_add_cancel,hu0]⟩,rfl⟩
  have hi (t : R) (g : M) : IsUnit (u t * g) ↔ IsUnit g := by
    constructor
    · intro h
      have h' := (hunit (-t)).mul h
      rwa [← mul_assoc,hu,neg_add_cancel,hu0,one_mul] at h'
    · exact fun h => (hunit t).mul h
  have htrans (t r : R) (g : M) : u r * (u t * g) = u (r+t) * g := by
    rw [← mul_assoc,hu]
  have ht (j : ℕ) (hj : d ≤ j+1) : H j = ⊤ := by
    apply top_unique
    rw [← b.span_eq]
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨i,by omega,rfl⟩
  have hcard (j : Fin d) :
      Fintype.card R = Fintype.card (H j.val) * (Fintype.card k)^(d-(j.val+1)) := by
    let e : Fin (j.val+1) → Fin d := fun i => ⟨i.val,by omega⟩
    have he : Function.Injective e := fun a b h => Fin.ext (congrArg (fun x : Fin d => x.val) h)
    have eH : H j.val = Submodule.span k (Set.range (b ∘ e)) := by
      unfold H
      congr 1
      ext x
      constructor
      · rintro ⟨i,h,rfl⟩
        exact ⟨⟨i.val,by omega⟩,rfl⟩
      · rintro ⟨i,rfl⟩
        exact ⟨e i,Nat.le_of_lt_succ i.isLt,rfl⟩
    have hd : Module.finrank k R = d := by rw [Module.finrank_eq_card_basis b,Fintype.card_fin]
    have hD : Module.finrank k (H j.val) = j.val+1 := by
      rw [eH,finrank_span_eq_card (b.linearIndependent.comp e he),Fintype.card_fin]
    rw [Module.card_eq_pow_finrank (K := k) (V := R),
      Module.card_eq_pow_finrank (K := k) (V := H j.val),hd,hD,← pow_add,
      Nat.add_sub_of_le j.isLt]
  let Good := fun (f : ℕ → M → ℂ) => ∀ j g,
    (¬ IsUnit g → f j g = 0) ∧ (∀ t ∈ H j, f j (u t*g) = f j g) ∧
    (∑ t : R, f j (u t*g)) = 0
  have hv (f) (hf : Good f) (j : ℕ) (hj : d ≤ j+1) : f j = 0 := by
    funext g
    have h := (hf j g).2.2
    have he (t : R) : f j (u t*g) = f j g := (hf j g).2.1 t (by rw [ht j hj]; trivial)
    simp_rw [he] at h
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast (Fintype.card_pos (α := R)).ne')
  let W := Fin d × M → ℂ
  let A (f : W) (j : Fin d) (g : M) :=
    (∑ r : H j.val, f (j,u r.val*g)) / (Fintype.card (H j.val) : ℂ) -
    (∑ r : R, f (j,u r*g)) / (Fintype.card R : ℂ)
  let P : W →ₗ[ℂ] (ℕ → M → ℂ) :=
    { toFun := fun f j g => if hj : j < d then if IsUnit g then A f ⟨j,hj⟩ g else 0 else 0
      map_add' := by
        intro x y
        funext j g
        simp only [Pi.add_apply]
        split
        · split
          · simp only [A,W,Pi.add_apply,Finset.sum_add_distrib,add_div]
            ring
          · simp
        · simp
      map_smul' := by
        intro c x
        funext j g
        simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
        split
        · split
          · simp only [A,W,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
            ring
          · simp
        · simp }
  have hP (f : W) (j : Fin d) (g : M) : P f j.val g = if IsUnit g then A f j g else 0 := by
    simp only [P,LinearMap.coe_mk,AddHom.coe_mk,dif_pos j.isLt]
  have hP' (f : W) : Good (P f) := by
    intro j g
    by_cases hj : j < d
    · let l : Fin d := ⟨j,hj⟩
      change (¬IsUnit g → P f l.val g = 0) ∧ (∀ t ∈ H l.val, P f l.val (u t*g) = P f l.val g) ∧
        (∑ t : R, P f l.val (u t*g)) = 0
      simp only [hP,hi]
      by_cases hg : IsUnit g
      · simp only [if_pos hg,hg,if_true,not_true_eq_false,false_implies,true_and]
        constructor
        · intro t ht
          have h1 : (∑ r : H l.val, f (l,u r.val*(u t*g))) = ∑ r : H l.val, f (l,u r.val*g) := by
            apply Fintype.sum_equiv (Equiv.addRight (⟨t,ht⟩ : H l.val))
            intro r
            rw [htrans]
            rfl
          have h2 : (∑ r : R, f (l,u r*(u t*g))) = ∑ r : R, f (l,u r*g) := by
            apply Fintype.sum_equiv (Equiv.addRight t)
            intro r
            rw [htrans]
            rfl
          unfold A
          rw [h1,h2]
        · have hs (r : R) : (∑ t : R, f (l,u r*(u t*g))) = ∑ t : R, f (l,u t*g) := by
            apply Fintype.sum_equiv (Equiv.addLeft r)
            intro t
            rw [htrans]
            rfl
          simp only [A,Finset.sum_sub_distrib,← Finset.sum_div]
          have hx {I : Type} [Fintype I] [Nonempty I] (z : I → R) :
              (∑ t : R, ∑ r : I, f (l,u (z r)*(u t*g))) / (Fintype.card I : ℂ) =
              ∑ t : R, f (l,u t*g) := by
            rw [Finset.sum_comm]
            simp_rw [hs]
            rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_div_cancel_left₀]
            exact_mod_cast (Fintype.card_pos (α := I)).ne'
          rw [hx (fun r : H l.val => r.val),hx (fun r : R => r),sub_self]
      · simp [hg]
    · simp [P,hj]
  let T : (ℕ → M → ℂ) →ₗ[ℂ] W :=
    { toFun := fun f j => f j.1.val j.2
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have he (f) (hf : Good f) : P (T f) = f := by
    funext j g
    by_cases hj : j < d
    · let l : Fin d := ⟨j,hj⟩
      rw [show j = l.val from rfl,hP]
      by_cases hg : IsUnit g
      · rw [if_pos hg]
        change ((∑ r : H j, f j (u r.val*g)) / (Fintype.card (H j) : ℂ) -
          (∑ r : R, f j (u r*g)) / (Fintype.card R : ℂ)) = _
        simp_rw [fun r : H j => (hf j g).2.1 r.val r.property]
        rw [(hf j g).2.2,zero_div,sub_zero,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
          mul_div_cancel_left₀ _ (by exact_mod_cast (Fintype.card_pos (α := H j)).ne')]
      · rw [if_neg hg,(hf _ _).1 hg]
    · have e : P (T f) j g = 0 := by simp [P,hj]
      rw [e,hv f hf j (by omega)]
      rfl
  let S := LinearMap.range P
  have hS : ∀ f, f ∈ S ↔ Good f := by
    intro f
    constructor
    · rintro ⟨x,rfl⟩
      exact hP' x
    · exact fun hf => ⟨T f,he f hf⟩
  haveI : Module.Finite ℂ S := Module.Finite.range P
  refine ⟨S,hS,fun f hf => hv f ((hS f).mp hf),inferInstance,?_⟩
  let B := T.comp S.subtype
  have hB : P.rangeRestrict.comp B = LinearMap.id := by
    apply LinearMap.ext
    intro f
    exact Subtype.ext (he f.val ((hS _).mp f.property))
  have ht' : LinearMap.trace ℂ W (T.comp P) = (Module.finrank ℂ S : ℂ) := by
    have h := LinearMap.trace_comp_comm' P.rangeRestrict B
    rw [hB,LinearMap.trace_id] at h
    exact h
  let Z := Finset.univ.filter (fun g : M => IsUnit g)
  have hZ : Z.card = Nat.card G := by
    let e : G → ↥Z := fun g => ⟨g.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,g.isUnit⟩⟩
    have h : Function.Bijective e := by
      constructor
      · exact fun a b he => Units.ext (congrArg Subtype.val he)
      · intro g
        obtain ⟨w,hw⟩ := (Finset.mem_filter.mp g.property).2
        exact ⟨w,Subtype.ext hw⟩
    rw [Nat.card_congr (Equiv.ofBijective e h),Nat.card_eq_fintype_card,Fintype.card_coe]
  let a (j : Fin d) := (1 : ℂ)/(Fintype.card (H j.val) : ℂ) - 1/(Fintype.card R : ℂ)
  have diag (j : Fin d) (g : M) :
      T (P (Pi.single (j,g) 1)) (j,g) = if IsUnit g then a j else 0 := by
    change P (Pi.single (j,g) 1) j.val g = _
    rw [hP]
    by_cases hg : IsUnit g
    · have heq (r : R) : u r * g = g ↔ r = 0 := by
        constructor
        · intro e
          have h1 := hg.mul_right_cancel (e.trans (one_mul g).symm)
          have hf := congrArg (fun x : M => x 0 1) h1
          simpa [u,M,Matrix.one_apply] using hf
        · rintro rfl
          rw [hu0,one_mul]
      have eq (r : H j.val) : u r.val * g = g ↔ r = 0 :=
        (heq _).trans (by simp)
      rw [if_pos hg,if_pos hg]
      unfold A a
      congr 2
      all_goals
        first
        | simp [Pi.single_apply,eq,heq]
        | rfl
    · simp [hg]
  have tr : LinearMap.trace ℂ W (T.comp P) =
      ∑ j : Fin d, (Nat.card G : ℂ) * a j := by
    rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin d × M))]
    simp only [Matrix.trace,Matrix.diag_apply,LinearMap.toMatrix_apply,Pi.basisFun_repr,
      Pi.basisFun_apply,LinearMap.comp_apply,Fintype.sum_prod_type,diag]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,hZ]
  have hc (j : Fin d) : a j * (Fintype.card R : ℂ) =
      ((Fintype.card k ^ (d-(j.val+1)) - 1 : ℕ) : ℂ) := by
    have hn : (Fintype.card R : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := R)).ne'
    have hx : (Fintype.card (H j.val) : ℂ) ≠ 0 :=
      by exact_mod_cast (Fintype.card_pos (α := H j.val)).ne'
    unfold a
    rw [sub_mul,div_mul_cancel₀ _ hn,Nat.cast_sub (by
      exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (Fintype.card_pos (α := k)).ne')),Nat.cast_one]
    rw [hcard j,Nat.cast_mul,← mul_assoc,div_mul_cancel₀ _ hx,one_mul]
  have eq : (Module.finrank ℂ S : ℂ) * (Fintype.card R : ℂ) =
      ((Nat.card G * ∑ j ∈ Finset.range d, (Fintype.card k ^ (d - (j + 1)) - 1) : ℕ) : ℂ) := by
    rw [← ht',tr,Finset.sum_mul,Nat.cast_mul,Nat.cast_sum,Finset.mul_sum]
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_assoc,hc]
  exact_mod_cast eq
