import Mathlib

theorem Conjectures.Liuxiv.AffineRotationTraceOneSplitting : (∀ (n : ℕ) [NeZero n] (k : Type) [Field k] [Fintype k]
    (ψ : AddChar k ℂ) (c : ZMod n → k) (ζ : AddChar (ZMod n) ℂ),
  ψ ≠ 0 → (∀ i, c i ≠ 0) → Function.Injective ζ →
  let χ := fun x : ZMod n → k => ψ (∑ i, c i * x i)
  let W : Matrix (ZMod n) (ZMod n) ℂ := Matrix.of fun i j => if i = j + 1 then 1 else 0
  let P := fun a : ZMod n => Matrix.of fun i j : ZMod n => ζ (a * (i - j)) / (n : ℂ)
  (∃ x, χ x ≠ 1) ∧
  (∀ t : ZMod n, (∀ x, χ (fun i => x (i + t)) = χ x) ↔ ∀ i, c (i + t) = c i) ∧
  orderOf W = n ∧ (∑ a, P a) = 1 ∧
  (∀ a b, P a * P b = if a = b then P a else 0) ∧
  (∀ a, (P a).conjTranspose = P a ∧ (P a).trace = 1 ∧
    W * P a = ζ (-a) • P a ∧
    LinearMap.range (P a).mulVecLin = Module.End.eigenspace W.mulVecLin (ζ (-a)) ∧
    Module.finrank ℂ (Module.End.eigenspace W.mulVecLin (ζ (-a))) = 1)) := by
  classical
  intro n _ k _ _ ψ c ζ hψ hc hζ χ W P
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hp : ζ.IsPrimitive := AddChar.zmod_char_primitive_of_eq_one_only_at_zero n ζ
    (fun a h => hζ (h.trans ζ.map_zero_eq_one.symm))
  obtain ⟨w,hw⟩ := AddChar.ne_zero_iff.mp hψ
  have hsingle (i : ZMod n) (u : k) :
      χ (fun j => if j = i then u else 0) = ψ (c i * u) := by
    simp [χ,mul_ite]
  have hrow (i j) : W i j = if j = i - 1 then 1 else 0 := by
    simp [W,eq_sub_iff_add_eq,eq_comm]
  have hpow (m : ℕ) (i j) : (W ^ m) i j = if i = j + (m : ZMod n) then 1 else 0 := by
    induction m generalizing i with
    | zero => simp [Matrix.one_apply]
    | succ m ih =>
      rw [pow_succ', Matrix.mul_apply]
      simp [hrow, ih, eq_sub_iff_add_eq, add_assoc, eq_comm]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · refine ⟨fun j => if j = 0 then w / c 0 else 0,?_⟩
    rw [hsingle, mul_div_cancel₀ _ (hc 0)]
    exact hw
  · intro t
    constructor
    · intro h i
      by_contra hne
      let u := w / (c (i+t) - c i)
      have hh := h (fun j => if j = i+t then u else 0)
      simp only [add_left_inj,hsingle] at hh
      apply hw
      have he : (c (i+t) - c i) * u = w :=
        mul_div_cancel₀ _ (sub_ne_zero.mpr hne)
      rw [← he, sub_mul, sub_eq_add_neg, AddChar.map_add_eq_mul, ← hh,
        ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    · intro h x
      apply congrArg ψ
      refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight t) (fun i => c i * x i))
      simp [h]
  · apply (orderOf_eq_iff (NeZero.pos n)).mpr
    constructor
    · ext i j
      simp [hpow, Matrix.one_apply]
    · intro m hmn hm hm'
      have hne : (m : ZMod n) ≠ 0 := fun e =>
        (Nat.not_le.mpr hmn) (Nat.le_of_dvd hm ((ZMod.natCast_eq_zero_iff _ _).mp e))
      have he := hpow m 0 0
      rw [hm'] at he
      simp [hne.symm] at he
  · ext i j
    rw [Matrix.sum_apply]
    simp only [P, Matrix.of_apply, ← Finset.sum_div, AddChar.sum_mulShift _ hp,
      ZMod.card, sub_eq_zero, Matrix.one_apply]
    split <;> simp [hn]
  · intro a b
    ext i j
    rw [Matrix.mul_apply]
    have eq (r) : P a i r * P b r j = ζ (a*i-b*j) * ζ (r*(b-a)) / ((n:ℂ)*(n:ℂ)) := by
      simp only [P,Matrix.of_apply,div_mul_div_comm,← AddChar.map_add_eq_mul]
      congr 2
      ring
    simp only [eq, ← Finset.sum_div, ← Finset.mul_sum, AddChar.sum_mulShift _ hp,
      ZMod.card, sub_eq_zero]
    by_cases h : a = b
    · subst b
      simp [P, mul_sub]
      field_simp
    · simp [h,Ne.symm h]
  · intro a
    have hwp : W * P a = ζ (-a) • P a := by
      ext i j
      rw [Matrix.mul_apply]
      simp only [hrow, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      simp [P,← mul_div_assoc,← AddChar.map_add_eq_mul]
      congr 2
      ring
    refine ⟨?_,?_,hwp,?_⟩
    · ext i j
      have hstar (b) : star (ζ b) = ζ (-b) :=
        AddChar.starComp_apply (φ := ζ) (by rw [ZMod.ringChar_zmod_n]; exact NeZero.pos _) b
      simp only [Matrix.conjTranspose_apply, P, Matrix.of_apply, star_div₀, hstar,
        star_natCast, ← mul_neg, neg_sub]
    · simp [Matrix.trace, P, ZMod.card, nsmul_eq_mul, hn]
    let v := fun i => ζ (a*i)
    let L := Module.End.eigenspace W.mulVecLin (ζ (-a))
    have hle : LinearMap.range (P a).mulVecLin ≤ L := by
      rintro _ ⟨z,rfl⟩
      rw [show L = _ from rfl, Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply,
        Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hwp, Matrix.smul_mulVec]
    have hv : v ∈ LinearMap.range (P a).mulVecLin := by
      refine ⟨Pi.single 0 (n:ℂ), ?_⟩
      funext i
      simp [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply, P,
        mul_ite, hn, v]
    have hsp : L ≤ Submodule.span ℂ {v} := by
      intro z hz
      have hz' := Module.End.mem_eigenspace_iff.mp hz
      have hstep (i : ZMod n) : z (i+1) = ζ a * z i := by
        have he := congrFun hz' (i+1)
        simp [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, hrow, ite_mul] at he
        calc
          _ = (ζ a * ζ (-a)) * z (i+1) := by rw [← AddChar.map_add_eq_mul]; simp
          _ = _ := by rw [mul_assoc, ← he]
      rw [Submodule.mem_span_singleton]
      refine ⟨z 0, ?_⟩
      funext i
      obtain ⟨m,rfl⟩ := ZMod.natCast_zmod_surjective i
      change z 0 * ζ (a * (m : ZMod n)) = z _
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.cast_succ,hstep,mul_add,mul_one,AddChar.map_add_eq_mul,← ih]
        ring
    have he : LinearMap.range (P a).mulVecLin = L :=
      le_antisymm hle (hsp.trans ((Submodule.span_singleton_le_iff_mem _ _).mpr hv))
    have hd : L = Submodule.span ℂ {v} :=
      le_antisymm hsp ((Submodule.span_singleton_le_iff_mem _ _).mpr (hle hv))
    have hnz : v ≠ 0 := fun h => by simpa [v] using congrFun h 0
    exact ⟨he, by change Module.finrank ℂ L = 1; rw [hd]; exact finrank_span_singleton hnz⟩

