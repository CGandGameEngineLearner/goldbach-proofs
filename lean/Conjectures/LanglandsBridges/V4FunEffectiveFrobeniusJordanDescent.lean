import Mathlib
import Conjectures.LanglandsBridges.BridgeCyclicJordanEnvelope
import Conjectures.LanglandsBridges.SatakeMultiplicativeJordanFunctor
open Conjectures.LanglandsBridges
-- SPDX-License-Identifier: Apache-2.0
-- The separated binomial interpolation and separability arguments below adapt
-- BridgeCyclicJordanEnvelope and BridgeEffectiveJordanReflection, respectively,
-- from CGandGameEngineLearner/goldbach-proofs (Conjectures.LanglandsBridges).
-- Here only the unipotent variable is interpolated, on the finite-index progression.
namespace FDJordan
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
abbrev GLu (k : Type) [Field k] (n : ℕ) := (Matrix (Fin n) (Fin n) k)ˣ
noncomputable def valueP {n : ℕ} (x : GLu k n) (f : MvPolynomial (Bool × Fin n × Fin n) k) :=
  MvPolynomial.eval (fun i => (if i.1 then x else x⁻¹).val i.2.1 i.2.2) f
set_option maxHeartbeats 1900000 in
theorem interp {n : ℕ} (u : GLu k n) (hu : IsNilpotent (u.val - 1)) (d : ℕ) (hd : d ≠ 0)
    (f : MvPolynomial (Bool × Fin n × Fin n) k)
    (hf : ∀ i : ℕ, valueP (u ^ (d*i)) f = 0) : valueP u f = 0 := by
  classical
  have co (e : ℤ) (i j : Fin n) : ∃ p : Polynomial k,
      ∀ b : ℤ, p.eval (b:k) = (u ^ (e*b)).val i j := by
    obtain ⟨m, hm⟩ := hu
    set N := u.val - 1 with hN
    have huN : u.val = 1 + N := by rw [hN]; abel
    let W : ℤ → Matrix (Fin n) (Fin n) k := fun z =>
      ∑ i ∈ Finset.range (m + 1), ((Ring.choose z i : ℤ) : k) • N ^ i
    have hW0 : W 0 = 1 := by
      simp only [W]
      rw [Finset.sum_range_succ']
      simp [Ring.choose_zero_succ]
    have hW1 : ∀ z, W (z + 1) = u.val * W z := by
      intro z
      have h1 : W (z + 1) = (∑ i ∈ Finset.range m, ((Ring.choose z i : ℤ) : k) • N ^ (i + 1))
          + W z := by
        simp only [W]
        rw [Finset.sum_range_succ', Finset.sum_range_succ' (fun i => ((Ring.choose z i : ℤ) : k) • N ^ i),
          ← add_assoc, ← Finset.sum_add_distrib]
        simp only [Ring.choose_succ_succ, Ring.choose_zero_right, Int.cast_add, add_smul]
      have h2 : N * W z = ∑ i ∈ Finset.range m, ((Ring.choose z i : ℤ) : k) • N ^ (i + 1) := by
        simp only [W]
        rw [Finset.sum_range_succ, hm, smul_zero, mul_add, mul_zero, Finset.mul_sum]
        simp [pow_succ']
      rw [h1, huN, add_mul, one_mul, h2, add_comm]
    have hWz : ∀ z : ℤ, (u ^ z).val = W z := by
      intro z
      induction z using Int.induction_on with
      | zero => simp [hW0]
      | succ i ih => rw [hW1, ← ih, add_comm, zpow_add, zpow_one, Units.val_mul]
      | pred i ih =>
        have h1 := hW1 (-(i : ℤ) - 1)
        rw [sub_add_cancel, ← ih] at h1
        rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Units.val_mul, h1, ← mul_assoc,
          ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul, ← sub_eq_neg_add]
    have hch : ∀ (z : ℤ) (i : ℕ), ((Ring.choose z i : ℤ) : k)
        = (descPochhammer k i).eval (z : k) * ((i.factorial : k))⁻¹ := by
      intro z i
      have h1 := Ring.descPochhammer_eq_factorial_smul_choose z i
      rw [← Polynomial.eval_eq_smeval] at h1
      rw [← descPochhammer_eval_cast, h1]
      have : (i.factorial : k) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero i)
      push_cast [nsmul_eq_mul]
      field_simp
    refine ⟨∑ l ∈ Finset.range (m+1), (descPochhammer k l).comp
      (Polynomial.C (e:k) * Polynomial.X) * Polynomial.C (l.factorial:k)⁻¹ *
        Polynomial.C ((N^l) i j),?_⟩
    intro b
    rw [hWz]
    simp [W,Polynomial.eval_finsetSum,Polynomial.eval_comp,Matrix.sum_apply,hch]
  have rep (g : MvPolynomial (Bool × Fin n × Fin n) k) :
      ∃ p : Polynomial k, ∀ b : ℤ, p.eval (b:k) = valueP (u ^ b) g := by
    induction g using MvPolynomial.induction_on with
    | C a => exact ⟨Polynomial.C a,fun b => by simp [valueP]⟩
    | add p q hp hq =>
      obtain ⟨p',ep⟩ := hp
      obtain ⟨q',eq⟩ := hq
      exact ⟨p'+q',fun b => by rw [Polynomial.eval_add,ep,eq];simp [valueP]⟩
    | mul_X p x hp =>
      obtain ⟨p',ep⟩ := hp
      obtain ⟨q',eq⟩ := co (if x.1 then 1 else -1) x.2.1 x.2.2
      refine ⟨p'*q',fun b => ?_⟩
      rw [Polynomial.eval_mul,ep,eq]
      cases h : x.1 <;> simp [valueP,h]
  obtain ⟨p,ep⟩ := rep f
  have pz : p = 0 := by
    by_contra ne
    have fi := Polynomial.finite_setOf_isRoot ne
    have inc : Set.range (fun i : ℕ => (((d*i : ℕ) : ℤ):k)) ⊆ {x | p.IsRoot x} := by
      rintro _ ⟨i,rfl⟩
      rw [Set.mem_setOf_eq,Polynomial.IsRoot.def,ep,zpow_natCast]
      exact hf i
    apply (Set.infinite_range_of_injective (f := fun i : ℕ => (((d*i : ℕ) : ℤ):k)) ?_) (fi.subset inc)
    intro i j e
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd) (by dsimp only at e; exact_mod_cast e)
  simpa [pz] using (ep 1).symm
set_option maxHeartbeats 2000000 in
theorem ssroot (N m : ℕ) (gA : GLu k N) (hm : m ≠ 0)
    (hss : Module.End.IsSemisimple (gA ^ m).val.toLin') : Module.End.IsSemisimple gA.val.toLin' := by
  classical
  let f : Module.End k (Fin N → k) := gA.val.toLin'
  have hfm : (gA ^ m).val.toLin' = f ^ m := by
    rw [Units.val_pow_eq_pow_val, Matrix.toLin'_pow]
  have hwm : (f ^ m).IsSemisimple := by
    rw [← hfm]
    exact hss
  have hinjw : Function.Injective (f ^ m) := by
    rw [← hfm]
    intro x y hxy
    have h1 : ∀ z, (gA ^ m)⁻¹.val.mulVec ((gA ^ m).val.toLin' z) = z := by
      intro z
      rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
    rw [← h1 x, hxy, h1]
  change f.IsSemisimple
  let q := minpoly k (f ^ m)
  have hgs : q.Separable := PerfectField.separable_iff_squarefree.2 hwm.minpoly_squarefree
  have hg0 : q.coeff 0 ≠ 0 := by
    intro h0
    have h1 : (f ^ m).HasEigenvalue 0 := by
      rw [Module.End.hasEigenvalue_iff_isRoot, Polynomial.IsRoot.def, ← Polynomial.coeff_zero_eq_eval_zero]
      exact h0
    obtain ⟨x, hx⟩ := h1.exists_hasEigenvector
    refine hx.2 (hinjw ?_)
    rw [hx.apply_eq_smul, zero_smul, map_zero]
  have hsep : (Polynomial.expand k m q).Separable := by
    have h1 : IsCoprime (Polynomial.expand k m q) (Polynomial.expand k m (Polynomial.derivative q)) :=
      IsCoprime.map hgs (Polynomial.expand k m).toRingHom
    have h2 : IsCoprime (Polynomial.expand k m q) (Polynomial.X ^ (m - 1)) := by
      refine IsCoprime.pow_right (IsCoprime.symm ?_)
      refine (Polynomial.irreducible_X.coprime_iff_not_dvd).2 fun h => hg0 ?_
      have h3 := Polynomial.X_dvd_iff.1 h
      rwa [Polynomial.coeff_expand (Nat.pos_of_ne_zero hm), if_pos (dvd_zero m), Nat.zero_div] at h3
    have h3 : IsUnit ((m : Polynomial k)) := by
      rw [← Polynomial.C_eq_natCast]
      exact Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 hm))
    change IsCoprime _ _
    rw [Polynomial.derivative_expand]
    obtain ⟨v, hv⟩ := h3.exists_left_inv
    exact h1.mul_right (IsCoprime.mul_right ⟨0, v, by rw [zero_mul, zero_add, hv]⟩ h2)
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsep.squarefree ?_
  rw [Polynomial.expand_aeval]
  exact minpoly.aeval _ _
theorem ssnat {m : ℕ} (s : GLu k m) (hs : Module.End.IsSemisimple s.val.toLin') (i : ℕ) :
    Module.End.IsSemisimple (s ^ i).val.toLin' := by
  rw [Units.val_pow_eq_pow_val,Matrix.toLin'_pow]
  exact hs.pow _
theorem ssint {m : ℕ} (s : GLu k m) (hs : Module.End.IsSemisimple s.val.toLin') (z : ℤ) :
    Module.End.IsSemisimple (s ^ z).val.toLin' := by
  have iv : Module.End.IsSemisimple (s⁻¹).val.toLin' := by
    let L := Matrix.toLinAlgEquiv' (R:=k) (n:=Fin m)
    let C := Algebra.adjoin k {L s.val}
    let a : C := ⟨L s.val,Algebra.subset_adjoin (Set.mem_singleton _)⟩
    have e : L (s⁻¹).val * L s.val = 1 := by rw [←map_mul,Units.inv_mul,map_one]
    have j : Function.Injective (LinearMap.mulLeft k a) := by
      intro u v eq
      have ee : L s.val * u.val = L s.val * v.val := congrArg Subtype.val eq
      apply Subtype.ext
      simpa only [←mul_assoc,e,one_mul] using congrArg (L (s⁻¹).val * ·) ee
    obtain ⟨b,hb⟩ := ((LinearMap.injective_iff_surjective (f:=LinearMap.mulLeft k a)).mp j) (1 : C)
    have h : L s.val * b.val = 1 := congrArg Subtype.val hb
    apply hs.of_mem_adjoin_singleton
    change L (s⁻¹).val ∈ C
    rw [show L (s⁻¹).val = b.val by calc
      _ = L (s⁻¹).val * (L s.val * b.val) := by rw [h,mul_one]
      _ = b.val := by rw [←mul_assoc,e,one_mul]]
    exact b.property
  cases z with
  | ofNat i => exact_mod_cast ssnat s hs i
  | negSucc i => simpa [zpow_negSucc,inv_pow] using ssnat _ iv (i+1)
theorem unnat {m : ℕ} (u : GLu k m) (hu : IsNilpotent (u.val-1)) (i : ℕ) :
    IsNilpotent ((u ^ i).val-1) := by
  rw [Units.val_pow_eq_pow_val]
  have h : Commute (∑ j ∈ Finset.range i, u.val^j) (u.val-1) := by
    apply Commute.sub_right _ (Commute.one_right _)
    apply Commute.sum_left;intro j _;exact (Commute.refl _).pow_left _
  simpa only [geom_sum_mul] using h.isNilpotent_mul_left hu
theorem unint {m : ℕ} (u : GLu k m) (hu : IsNilpotent (u.val-1)) (i : ℤ) :
    IsNilpotent ((u ^ i).val-1) := by
  have iv : IsNilpotent ((u⁻¹).val - 1) := by
    have c : Commute u⁻¹.val u.val := (Commute.refl u).inv_left.units_val
    simpa [mul_sub,Units.inv_mul] using ((c.sub_right (Commute.one_right _)).isNilpotent_mul_left hu).neg
  cases i with
  | ofNat i => exact_mod_cast unnat _ hu i
  | negSucc i => simpa [zpow_negSucc,inv_pow] using unnat _ iv (i+1)
theorem unique {m : ℕ} {s u a b : GLu k m} (c : Commute s u)
    (hs : Module.End.IsSemisimple s.val.toLin') (hu : IsNilpotent (u.val-1))
    (t : Commute a b) (ha : Module.End.IsSemisimple a.val.toLin') (hb : IsNilpotent (b.val-1))
    (e : s*u=a*b) : s = a ∧ u = b := by
  let L := Matrix.toLinAlgEquiv' (R:=k) (n:=Fin m)
  have p := c.units_val.sub_right (Commute.one_right _)
  have q := t.units_val.sub_right (Commute.one_right _)
  have l : L (s.val * (u.val-1)) + L s.val = L (a.val * (b.val-1)) + L a.val := by
    rw [←map_add,←map_add,mul_sub,mul_sub,mul_one,mul_one,sub_add_cancel,sub_add_cancel]
    exact congrArg L (congrArg Units.val e)
  have b1 := Module.End.isNilpotent_isSemisimple_unique ((p.isNilpotent_mul_left hu).map L)
    hs ((q.isNilpotent_mul_left hb).map L) ha (((Commute.refl _).mul_right p).symm.map L)
    (((Commute.refl _).mul_right q).symm.map L) l
  have eq : s = a := Units.ext (L.injective b1.2)
  rw [eq] at e
  exact ⟨eq,mul_left_cancel e⟩
end FDJordan
open FDJordan
set_option maxHeartbeats 8200000 in

theorem Conjectures.LanglandsBridges.V4FunEffectiveFrobeniusJordanDescent : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
      (G H D : Type) [Group G] [Group H] [Group D] [Finite D]
      (p : G →* H) (d : G →* D) (m n : ℕ)
      (A : G →* (Matrix (Fin m) (Fin m) k)ˣ)
      (B : H →* (Matrix (Fin n) (Fin n) k)ˣ)
      (P : Fin n → Fin n → MvPolynomial (Bool × Fin m × Fin m) k),
    let ev := fun (a : (Matrix (Fin m) (Fin m) k)ˣ)
        (f : MvPolynomial (Bool × Fin m × Fin m) k) =>
      MvPolynomial.eval (fun i => (if i.1 then a else a⁻¹).val i.2.1 i.2.2) f
    let jd := fun {L : Type} [Group L] {r : ℕ}
        (T : L →* (Matrix (Fin r) (Fin r) k)ˣ) (x s u : L) =>
      x = s * u ∧ Commute s u ∧ Module.End.IsSemisimple (T s).val.toLin' ∧
        IsNilpotent ((T u).val - 1)
    Function.Injective A → Function.Injective B → Function.Surjective p →
    (∀ x ∈ d.ker, p x = 1 → x = 1) →
    (∀ a, (∀ f, (∀ x ∈ d.ker, ev (A x) f = 0) → ev a f = 0) →
      ∃ x ∈ d.ker, A x = a) →
    (∀ x ∈ d.ker, ∀ i j, (B (p x)).val i j = ev (A x) (P i j)) →
    ∃ (S U : G → G) (T V : H → H),
      (∀ g s u, jd A g s u ↔ s = S g ∧ u = U g) ∧
      (∀ h s u, jd B h s u ↔ s = T h ∧ u = V h) ∧
      (∀ g, U g ∈ d.ker ∧ d (S g) = d g ∧
        T (p g) = p (S g) ∧ V (p g) = p (U g)) ∧
      (∀ g (z : ℤ), S (g ^ z) = S g ^ z ∧ U (g ^ z) = U g ^ z) ∧
      (∀ h (z : ℤ), T (h ^ z) = T h ^ z ∧ V (h ^ z) = V h ^ z) ∧
      ∀ g h, d g = d h → ∀ c ∈ d.ker,
        (T (p h) = p c * T (p g) * (p c)⁻¹ ↔ S h = c * S g * c⁻¹)) := by
  classical
  intro k _ _ _ G H D _ _ _ _ p d m n A B P ev jd iA iB sur inj alg pol
  let N := Nat.card D
  have hn : N ≠ 0 := Nat.card_pos.ne'
  have ker (g : G) : g ^ N ∈ d.ker := by
    change d _ = 1
    rw [map_pow];exact pow_card_eq_one'
  have existe (g : G) : ∃ s u, jd A g s u ∧ u ∈ d.ker := by
    obtain ⟨a,b,c,e,s,t,_⟩ := BridgeCyclicJordanEnvelope k m (A g)
    obtain ⟨a',b',c',e',s',t',en⟩ := BridgeCyclicJordanEnvelope k m (A (g^N))
    rw [map_pow,e,c.mul_pow] at e'
    obtain ⟨ha,hb⟩ := FDJordan.unique (c.pow_pow N N) (ssnat _ s _) (unnat _ t _) c' s' t' e'
    obtain ⟨u,hu,eu⟩ := alg b (by
      intro f h
      apply interp b t N hn
      intro i
      rw [pow_mul,hb]
      have l := en f (fun r => by rw [←map_pow];exact h _ (d.ker.pow_mem (ker g) _)) 0 i
      simpa only [valueP,zpow_zero,one_mul,zpow_natCast] using l)
    have es : A (g*u⁻¹) = a := by rw [map_mul,map_inv,eu,e,mul_inv_cancel_right]
    refine ⟨g*u⁻¹,u,⟨by group,?_,by rw [es];exact s,by rw [eu];exact t⟩,hu⟩
    change _ * _ = _ * _
    apply iA
    rw [map_mul A _ u,map_mul A u,es,eu,c.eq]
  choose S U hsu hk using existe
  let C := d.ker.map A
  let a : d.ker →* C := (A.comp d.ker.subtype).codRestrict C (fun x => ⟨x,x.property,rfl⟩)
  let E := MulEquiv.ofBijective a (show Function.Bijective a from ⟨
    fun x y e => Subtype.ext (iA (congrArg Subtype.val e)), by
      rintro ⟨z,g,hg,rfl⟩; exact ⟨⟨g,hg⟩,rfl⟩⟩)
  let r := ((B.comp p).comp d.ker.subtype).comp E.symm.toMonoidHom
  have re (x : d.ker) : r (E x) = B (p x) := by
    change B (p (E.symm (E x)).val) = _
    rw [E.symm_apply_apply]
  have rp (x : C) (i j) : (r x).val i j = ev x.val (P i j) := by
    obtain ⟨z,rfl⟩ := E.surjective x
    rw [re]
    exact pol z z.property _ _
  have comp (g) : jd B (p g) (p (S g)) (p (U g)) := by
    obtain ⟨e,c,ss,uu⟩ := hsu g
    let x : d.ker := ⟨S g ^ N,ker _⟩
    let y : d.ker := ⟨U g,hk g⟩
    have cx : Commute x y := Subtype.ext (c.pow_left N).eq
    have sx : Module.End.IsSemisimple (E x).val.val.toLin' := by
      change Module.End.IsSemisimple (A (S g ^ N)).val.toLin'
      rw [map_pow]
      exact ssnat _ ss _
    obtain ⟨l,t,_⟩ := SatakeMultiplicativeJordanFunctor k m n C r P rp
      (E x) (E y) (cx.map E) sx uu
    rw [re] at l t
    change Module.End.IsSemisimple (B (p (S g ^ N))).val.toLin' at l
    rw [map_pow,map_pow] at l
    exact ⟨(congrArg p e).trans (map_mul _ _ _),c.map p,ssroot _ _ _ hn l,t⟩
  choose f ef using sur
  let T := fun h => p (S (f h))
  let V := fun h => p (U (f h))
  have bh (h) : jd B h (T h) (V h) := by
    have w := comp (f h)
    rw [ef] at w
    exact w
  have classify {L : Type} [Group L] {l : ℕ} (R : L →* GLu k l) (ir : Function.Injective R)
      (x : L) (s u : L) (h : jd R x s u) :
      ∀ a b, jd R x a b ↔ a = s ∧ b = u := by
    intro a b
    constructor
    · rintro ⟨e,c,t,w⟩
      obtain ⟨t1,t2⟩ := FDJordan.unique (c.map R) t w (h.2.1.map R) h.2.2.1 h.2.2.2
        (by rw [←map_mul,←map_mul,←e,←h.1])
      exact ⟨ir t1, ir t2⟩
    · rintro ⟨rfl,rfl⟩;exact h
  have az {L : Type} [Group L] {l : ℕ} (R : L →* GLu k l)
      (x s u : L) (h : jd R x s u) (z : ℤ) : jd R (x^z) (s^z) (u^z) := by
    obtain ⟨e,c,h,t⟩ := h
    refine ⟨by rw [e,c.mul_zpow],(c.zpow_left _).zpow_right _,?_,?_⟩
    · rw [map_zpow];exact ssint _ h _
    rw [map_zpow];exact unint _ t _
  have ds (g) : d (S g) = d g := by
    have w := congrArg d (hsu g).1
    rwa [map_mul,show d (U g) = 1 from hk g,mul_one,eq_comm] at w
  have ce (g) : p (S g) = T (p g) ∧ p (U g) = V (p g) :=
    (classify B iB _ _ _ (bh (p g)) _ _).mp (comp g)
  refine ⟨S,U,T,V,fun g => classify _ iA _ _ _ (hsu g),fun h => classify _ iB _ _ _ (bh h),
    fun g => ⟨hk g,ds g,(ce g).1.symm,(ce g).2.symm⟩,?_,?_,?_⟩
  · intro g z
    obtain ⟨a,b⟩ := (classify _ iA _ _ _ (hsu (g^z)) _ _).mp (az _ _ _ _ (hsu g) z)
    exact ⟨a.symm,b.symm⟩
  · intro h z
    obtain ⟨a,b⟩ := (classify _ iB _ _ _ (bh (h^z)) _ _).mp (az _ _ _ _ (bh h) z)
    exact ⟨a.symm,b.symm⟩
  intro g h eq c hc
  rw [←(ce h).1,←(ce g).1,←map_inv,←map_mul,←map_mul]
  refine ⟨fun he => ?_,congrArg p⟩
  apply mul_inv_eq_one.mp
  apply inj
  · change d _ = 1
    simp only [map_mul,map_inv,ds,show d c = 1 from hc,eq,one_mul,inv_one,mul_one,mul_inv_cancel]
  rw [map_mul,map_inv,he,mul_inv_cancel]
