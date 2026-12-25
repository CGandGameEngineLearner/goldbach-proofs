import Mathlib

import Conjectures.Goldbach.AlpogeWangRamanujanSumDivisorPhaseIdentity
open Finset
namespace PrimitiveSplit
noncomputable section
open scoped Classical

def phase (q a : ℕ) (m : ℤ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((((a:ℝ)*m)/(q:ℝ) : ℝ):ℂ))
def U (q : ℕ) := (range q).filter (fun a => Nat.Coprime a q)
def ram (q : ℕ) (m : ℤ) := ∑ a ∈ U q, phase q a m
def S {d : ℕ} (χ : DirichletCharacter ℂ d) (q : ℕ) (m : ℤ) :=
  ∑ a ∈ U q, χ (a : ZMod d) * phase q a m

private lemma unitSum (q : ℕ) [NeZero q] (f : ℕ → ℂ) :
    ∑ z ∈ U q, f z = ∑ z : (ZMod q)ˣ, f (z:ZMod q).val := by
  symm
  refine sum_bij (fun z _ => (z:ZMod q).val) (fun z _ =>
    mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _),ZMod.val_coe_unit_coprime z⟩) ?_ ?_ (fun _ _ => rfl)
  · intro a _ b _ e
    exact Units.ext (ZMod.val_injective _ e)
  intro b h
  obtain ⟨l,t⟩ := mem_filter.mp h
  exact ⟨ZMod.unitOfCoprime b t,mem_univ _,ZMod.val_natCast_of_lt (mem_range.mp l)⟩

private lemma phaseZ (q a : ℕ) [NeZero q] (m : ℤ) :
    phase q a m = ZMod.stdAddChar ((m:ZMod q) * (a:ZMod q)) := by
  rw [show ((m:ZMod q) * (a:ZMod q)) = ((m*(a:ℤ):ℤ):ZMod q) by push_cast; rfl, ZMod.stdAddChar_coe]
  unfold phase
  congr 1
  push_cast
  ring

private lemma phaseAdd (d r a b : ℕ) [NeZero d] [NeZero r] (m : ℤ) :
    phase (d*r) (r*a+d*b) m = phase d a m * phase r b m := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  have hd : (d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hr : (r:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  field_simp

private lemma crt (d r : ℕ) [NeZero d] [NeZero r] (h : Nat.Coprime d r)
    (χ : DirichletCharacter ℂ d) (m : ℤ) :
    S χ (d*r) m = χ (r : ZMod d) * S χ d m * ram r m := by
  let e := ZMod.chineseRemainder h
  let c : (ZMod (d*r))ˣ ≃* (ZMod d)ˣ × (ZMod r)ˣ :=
    (Units.mapEquiv e.toMulEquiv).trans MulEquiv.prodUnits
  let w := (Equiv.mulLeft (ZMod.unitOfCoprime r h.symm)).prodCongr
    (Equiv.mulLeft (ZMod.unitOfCoprime d h))
  let v := w.trans c.toEquiv.symm
  unfold S ram
  rw [unitSum,unitSum,unitSum,← Equiv.sum_comp v,Fintype.sum_prod_type,mul_sum (a := χ (r:ZMod d)),sum_mul]
  refine sum_congr rfl fun x hx => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y hy => ?_
  let a := (x:ZMod d).val
  let b := (y:ZMod r).val
  let z := (v (x,y) : ZMod (d*r)).val
  have hc : e (v (x,y)) = ((r : ZMod d) * x, (d : ZMod r) * y) := by
    have hh : c (v (x,y)) = w (x,y) := c.apply_symm_apply _
    exact congrArg (fun t : (ZMod d)ˣ × (ZMod r)ˣ => ((t.1 : ZMod d),(t.2 : ZMod r))) hh
  have he : (z : ZMod (d*r)) = ((r*a+d*b:ℕ) : ZMod (d*r)) := by
    apply e.injective
    rw [show (z : ZMod (d*r)) = v (x,y) by exact ZMod.natCast_zmod_val _, hc, map_natCast]
    ext <;> simp [a,b]
  have hχ : (z : ZMod d) = (r : ZMod d) * a := by
    have hj := congrArg (ZMod.castHom (dvd_mul_right d r) (ZMod d)) he
    simpa [ZMod.natCast_self] using hj
  have hp : phase (d*r) z m = phase d a m * phase r b m := by
    rw [← phaseAdd, phaseZ, phaseZ,he]
  change χ (z : ZMod d) * phase (d*r) z m =
    χ (r:ZMod d) * (χ (a:ZMod d) * phase d a m) * phase r b m
  rw [hχ,map_mul,hp]
  ring

private lemma prim (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d)
    (h : ∀ k : ℕ, k ∣ d → k < d →
      ∃ u : ℕ, 1 ≤ u ∧ Nat.Coprime u d ∧ k ∣ (u - 1) ∧ χ (u : ZMod d) ≠ 1) :
    χ.IsPrimitive := by
  have hd : 0 < d := NeZero.pos _
  have h1 := χ.conductor_dvd_level
  apply le_antisymm (Nat.le_of_dvd hd h1)
  by_contra! hlt
  obtain ⟨u,hu,hud,hc,hn⟩ := h _ h1 hlt
  have he : (u:ZMod χ.conductor) = 1 := by
    have hy := (ZMod.natCast_eq_zero_iff (u-1) χ.conductor).mpr hc
    rw [Nat.cast_sub hu,Nat.cast_one] at hy
    exact sub_eq_zero.mp hy
  obtain ⟨hh,ψ,hψ⟩ := χ.factorsThrough_conductor
  apply hn
  rw [hψ,← ZMod.coe_unitOfCoprime u hud,DirichletCharacter.changeLevel_eq_cast_of_dvd,
    ZMod.coe_unitOfCoprime,ZMod.cast_natCast hh,he,map_one]

private lemma gauss {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (m : ℤ) :
    S χ d m = gaussSum χ (ZMod.stdAddChar.mulShift (m:ZMod d)) := by
  unfold S gaussSum U
  let f := fun a : ℕ => χ (a:ZMod d) * phase d a m
  trans ∑ a ∈ range d, f a
  · exact sum_filter_of_ne (by intro a ha hn; by_contra he; apply hn; rw [MulChar.map_nonunit χ
      (mt (ZMod.isUnit_iff_coprime a d).mp he),zero_mul])
  symm
  refine sum_bij (fun z _ => z.val) (fun z _ => mem_range.mpr (ZMod.val_lt _)) ?_ ?_ ?_
  · exact fun a _ b _ he => ZMod.val_injective _ he
  · exact fun a ha => ⟨(a:ZMod d),mem_univ _,ZMod.val_natCast_of_lt (mem_range.mp ha)⟩
  · intro a _
    simp only [f,phaseZ,AddChar.mulShift_apply,ZMod.natCast_zmod_val]

private lemma divram (r : ℕ) (m : ℤ) (hp : 1 ≤ r) :
    ram r m = ∑ d ∈ r.divisors.filter (fun k : ℕ => (k:ℤ) ∣ m),
      (d:ℂ) * (ArithmeticFunction.moebius (r/d) : ℂ) := by
  have hf : r.divisors.filter (fun k : ℕ => (k:ℤ) ∣ m) = (r.gcd m.natAbs).divisors := by
    ext d
    simp [Nat.mem_divisors, Nat.dvd_gcd_iff, Int.natCast_dvd, Nat.ne_of_gt hp,
      (Nat.gcd_pos_of_pos_left m.natAbs hp).ne']
  rw [hf]
  refine Eq.trans ?_ (Conjectures.Goldbach.AlpogeWangRamanujanSumDivisorPhaseIdentity r m hp).symm
  refine sum_congr rfl fun a _ => ?_
  unfold phase
  congr 1
  push_cast
  ring

private lemma ramneg (r : ℕ) (m : ℤ) (hp : 1 ≤ r) : ram r (-m) = ram r m := by
  rw [divram r _ hp,divram r _ hp]
  simp only [dvd_neg]

private lemma ramone (r : ℕ) (hp : 1 ≤ r) : ram r (-1) = (ArithmeticFunction.moebius r:ℂ) := by
  rw [ramneg r _ hp,divram r _ hp]
  have he : r.divisors.filter (fun k : ℕ => (k:ℤ) ∣ (1:ℤ)) = {1} := by
    ext a
    simp [Int.natCast_dvd, Nat.mem_divisors, Nat.ne_of_gt hp]
    by_cases h : a = 1 <;> simp [h]
  rw [he]
  simp

private lemma primEval {d : ℕ} [NeZero d] {χ : DirichletCharacter ℂ d}
    (hχ : χ.IsPrimitive) (m : ℤ) :
    S χ d m = star (χ (m:ZMod d)) * S χ d 1 := by
  rw [gauss,gauss,gaussSum_mulShift_of_isPrimitive _ hχ,gaussSum_mulShift_of_isPrimitive _ hχ]
  simp [MulChar.star_apply']

private lemma product (d r : ℕ) [NeZero d] [NeZero r] (h : Nat.Coprime d r)
    (χ : DirichletCharacter ℂ d) (m : ℤ) (hp : χ.IsPrimitive) :
    (∑ a ∈ U (d*r), star (χ (a:ZMod d)) * phase (d*r) a 1) * S χ (d*r) (-m) =
      (ArithmeticFunction.moebius r : ℂ) * d * star (χ (m:ZMod d)) * ram r m := by
  have hr := NeZero.pos r
  have he : (∑ a ∈ U (d*r), star (χ (a:ZMod d)) * phase (d*r) a 1) =
      star (S χ (d*r) (-1)) := by
    unfold S
    rw [star_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [star_mul',show star (phase (d*r) a (-1)) = phase (d*r) a 1 by
      unfold phase
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp only [map_mul,Complex.conj_ofReal,Complex.conj_I,map_ofNat]
      push_cast
      ring]
  have hm : S χ d (-m) = star (χ (m:ZMod d)) * S χ d (-1) := by
    rw [primEval hp (-m),primEval hp (-1),show ((-m:ℤ):ZMod d) = ((m:ZMod d) * ((-1:ℤ):ZMod d)) by simp,
      map_mul,star_mul',mul_assoc]
  have hnorm : star (S χ d (-1)) * S χ d (-1) = (d:ℂ) := by
    have hx : ‖S χ d (-1)‖ = Real.sqrt d := by
      rw [primEval hp (-1),norm_mul,norm_star,Int.cast_neg,Int.cast_one,
        show ‖χ (-1)‖ = 1 from χ.unit_norm_eq_one (-1),one_mul,
        gauss,gaussSum_mulShift_of_isPrimitive _ hp,Int.cast_one,map_one,one_mul]
      exact DirichletCharacter.norm_gaussSum_stdAddChar hp
    rw [Complex.star_def,Complex.conj_mul',hx,← Complex.ofReal_pow,Real.sq_sqrt (by positivity)]
    simp
  have hu : star (χ (r:ZMod d)) * χ (r:ZMod d) = 1 := by
    rw [MulChar.star_apply',← MulChar.mul_apply,inv_mul_cancel]
    exact MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr h.symm)
  rw [he,crt d r h,crt d r h,hm,ramneg r m hr,ramone r hr,star_mul',star_mul',star_intCast]
  calc
    _ = (star (χ (r:ZMod d)) * χ (r:ZMod d)) *
        (ArithmeticFunction.moebius r : ℂ) * (star (S χ d (-1)) * S χ d (-1)) *
        star (χ (m:ZMod d)) * ram r m := by ring
    _ = _ := by rw [hu,hnorm,one_mul]
end
end PrimitiveSplit
open PrimitiveSplit

theorem Conjectures.Goldbach.RoughPrimitiveGaussRamanujanFactorization : (by
  classical
  exact
    let e : ℝ → ℂ := fun t => Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))
    let ram : ℕ → ℤ → ℂ := fun r m =>
      ∑ a ∈ (Finset.range r).filter (fun a => Nat.Coprime a r),
        e (((a : ℝ) * (m : ℝ)) / (r : ℝ))
    (∀ (r : ℕ) (m : ℤ), 1 ≤ r →
      ram r m =
        ∑ k ∈ r.divisors.filter (fun k : ℕ => ((k : ℤ) ∣ m)),
          (k : ℂ) * (ArithmeticFunction.moebius (Nat.div r k) : ℂ)) ∧
    (∀ (d r : ℕ), 1 ≤ d → 1 ≤ r → Nat.Coprime d r →
      ∀ (χ : DirichletCharacter ℂ d) (m : ℤ),
        let τ : ℤ → ℂ := fun b =>
          ∑ a ∈ (Finset.range d).filter (fun a => Nat.Coprime a d),
            χ (a : ZMod d) * e (((a : ℝ) * (b : ℝ)) / (d : ℝ))
        let τind : ℤ → ℂ := fun b =>
          ∑ a ∈ (Finset.range (d * r)).filter (fun a => Nat.Coprime a (d * r)),
            χ (a : ZMod d) * e (((a : ℝ) * (b : ℝ)) / ((d * r : ℕ) : ℝ))
        let τindConj : ℂ :=
          ∑ a ∈ (Finset.range (d * r)).filter (fun a => Nat.Coprime a (d * r)),
            star (χ (a : ZMod d)) * e ((a : ℝ) / ((d * r : ℕ) : ℝ))
        (τind m = χ (r : ZMod d) * τ m * ram r m) ∧
        ((∀ k : ℕ, k ∣ d → k < d →
            ∃ u : ℕ, 1 ≤ u ∧ Nat.Coprime u d ∧ k ∣ (u - 1) ∧ χ (u : ZMod d) ≠ 1) →
          τ m = star (χ (m : ZMod d)) * τ 1 ∧
          τindConj * τind (-m) =
            (ArithmeticFunction.moebius r : ℂ) * (d : ℂ) *
              star (χ (m : ZMod d)) * ram r m))) := by
  classical
  refine ⟨divram,?_⟩
  intro d r hd hr h χ m
  have : NeZero d := ⟨Nat.ne_of_gt hd⟩
  have : NeZero r := ⟨Nat.ne_of_gt hr⟩
  refine ⟨crt d r h χ m, fun hc => ?_⟩
  have hχ := prim d χ hc
  refine ⟨primEval hχ m,?_⟩
  have he (a : ℕ) :
      Complex.exp (2 * Real.pi * Complex.I * (((a:ℝ)/((d*r:ℕ):ℝ):ℝ):ℂ)) = phase (d*r) a 1 := by
    simp [phase]
  exact (congrArg (fun z => z * S χ (d*r) (-m))
    (sum_congr (s₁ := U (d*r)) (s₂ := U (d*r)) rfl (fun a _ => congrArg (fun x => star (χ (a:ZMod d)) * x)
      (he a)))).trans (product d r h χ m hχ)
