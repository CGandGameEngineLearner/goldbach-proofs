import Conjectures.Kourovka.OddClassSpectrum.LowBase

namespace OddSpectrum.Paired

variable {G : Type*} [Group G]

abbrev fiber (π : G → ZMod 3) (a b : ZMod 3) :=
  {p : G × G // Commute p.1 p.2 ∧ π p.1 = a ∧ π p.2 = b}

variable (π : G → ZMod 3)

def swap (a b : ZMod 3) : fiber π a b ≃ fiber π b a where
  toFun p := ⟨(p.val.2, p.val.1), p.property.1.symm, p.property.2.2, p.property.2.1⟩
  invFun p := ⟨(p.val.2, p.val.1), p.property.1.symm, p.property.2.2, p.property.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

def shear (hm : ∀ x y, π (x * y) = π x + π y) (a b : ZMod 3) :
    fiber π a b ≃ fiber π a (a + b) where
  toFun p := ⟨(p.val.1, p.val.1 * p.val.2),
    (Commute.refl _).mul_right p.property.1, p.property.2.1,
    (hm _ _).trans (congrArg₂ (· + ·) p.property.2.1 p.property.2.2)⟩
  invFun p := ⟨(p.val.1, p.val.1⁻¹ * p.val.2),
    (Commute.inv_right_self _).mul_right p.property.1, p.property.2.1, by
      change π (p.val.1⁻¹ * p.val.2) = b
      apply add_left_cancel (a := π p.val.1)
      rw [← hm, mul_inv_cancel_left, p.property.2.2, p.property.2.1]⟩
  left_inv p := by
    apply Subtype.ext
    exact Prod.ext rfl (inv_mul_cancel_left _ _)
  right_inv p := by
    apply Subtype.ext
    exact Prod.ext rfl (mul_inv_cancel_left _ _)

def pairPartition :
    {p : G × G // Commute p.1 p.2} ≃ Σ z : ZMod 3 × ZMod 3, fiber π z.1 z.2 where
  toFun p := ⟨(π p.val.1, π p.val.2), ⟨p.val, p.property, rfl, rfl⟩⟩
  invFun p := ⟨p.2.val, p.2.property.1⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨a, b⟩, ⟨⟨x, y⟩, h, hx, hy⟩⟩
    change π x = a at hx
    change π y = b at hy
    subst a b
    rfl

private theorem sumThree (f : ZMod 3 → ℕ) :
    (∑ i, f i) = f 0 + f 1 + f 2 :=
  Fin.sum_univ_three f

theorem total [Finite G] (hm : ∀ x y, π (x * y) = π x + π y)
    {u v : ℕ} (h00 : Nat.card (fiber π 0 0) = u) (h10 : Nat.card (fiber π 1 0) = v) :
    Nat.card {p : G × G // Commute p.1 p.2} = u + 8 * v := by
  have h01 : Nat.card (fiber π 0 1) = v := (Nat.card_congr (swap π 0 1)).trans h10
  have h11 : Nat.card (fiber π 1 1) = v := (Nat.card_congr (shear π hm 1 0)).symm.trans h10
  have h12 : Nat.card (fiber π 1 2) = v := (Nat.card_congr (shear π hm 1 1)).symm.trans h11
  have h21 : Nat.card (fiber π 2 1) = v := (Nat.card_congr (swap π 2 1)).trans h12
  have h20 : Nat.card (fiber π 2 0) = v := (Nat.card_congr (shear π hm 2 1)).symm.trans h21
  have h22 : Nat.card (fiber π 2 2) = v := (Nat.card_congr (shear π hm 2 0)).symm.trans h20
  have h02 : Nat.card (fiber π 0 2) = v := (Nat.card_congr (swap π 0 2)).trans h20
  rw [Nat.card_congr (pairPartition π), Nat.card_sigma, Fintype.sum_prod_type]
  simp only [sumThree, h00, h01, h02, h10, h11, h12, h20, h21, h22]
  omega

theorem class_equation [Finite G] (hm : ∀ x y, π (x * y) = π x + π y)
    {u v : ℕ} (h00 : Nat.card (fiber π 0 0) = u) (h10 : Nat.card (fiber π 1 0) = v) :
    Nat.card (ConjClasses G) * Nat.card G = u + 8 * v := by
  rw [← card_comm_eq_card_conjClasses_mul_card]
  exact total π hm h00 h10

theorem three_classes [Finite G] (hm : ∀ x y, π (x * y) = π x + π y)
    {m s f : ℕ} (hG : Nat.card G = 3 * m)
    (h00 : Nat.card (fiber π 0 0) = m * s) (h10 : Nat.card (fiber π 1 0) = m * f) :
    3 * Nat.card (ConjClasses G) = s + 8 * f := by
  have hn : 0 < Nat.card G := Finite.card_pos
  apply Nat.eq_of_mul_eq_mul_right (show 0 < m by omega)
  calc
    3 * Nat.card (ConjClasses G) * m = Nat.card (ConjClasses G) * Nat.card G := by
      rw [hG]
      ring
    _ = m * s + 8 * (m * f) := class_equation π hm h00 h10
    _ = (s + 8 * f) * m := by ring

theorem classes [Finite G] (hm : ∀ x y, π (x * y) = π x + π y)
    {m s f : ℕ} (hG : Nat.card G = 3 * m)
    (h00 : Nat.card (fiber π 0 0) = m * s) (h10 : Nat.card (fiber π 1 0) = m * f) :
    Nat.card (ConjClasses G) = (s + 8 * f) / 3 := by
  have := three_classes π hm hG h00 h10
  omega

variable (ρ : G →* Multiplicative (ZMod 3))

def kernelPairs :
    fiber (fun x => (ρ x).toAdd) 0 0 ≃
      {p : ρ.ker × ρ.ker // Commute p.1 p.2} where
  toFun p := ⟨(⟨p.val.1, p.property.2.1⟩, ⟨p.val.2, p.property.2.2⟩),
    Subtype.ext p.property.1⟩
  invFun p := ⟨(p.val.1.val, p.val.2.val),
    congrArg Subtype.val p.property, p.val.1.property, p.val.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem zero_fiber :
    Nat.card (fiber (fun x => (ρ x).toAdd) 0 0) =
      Nat.card ρ.ker * Nat.card (ConjClasses ρ.ker) := by
  rw [Nat.card_congr (kernelPairs ρ), card_comm_eq_card_conjClasses_mul_card, mul_comm]

theorem card_eq_of_onto (ho : Function.Surjective ρ) :
    Nat.card G = 3 * Nat.card ρ.ker := by
  have hC : Nat.card (Multiplicative (ZMod 3)) = 3 := by
    change Nat.card (ZMod 3) = 3
    rw [Nat.card_eq_fintype_card, ZMod.card]
  rw [← Subgroup.card_ker_mul_card_of_surjective ho, hC, mul_comm]

theorem kernel_classes [Finite G] (ho : Function.Surjective ρ)
    {f : ℕ} (h10 : Nat.card (fiber (fun x => (ρ x).toAdd) 1 0) = Nat.card ρ.ker * f) :
    3 * Nat.card (ConjClasses G) = Nat.card (ConjClasses ρ.ker) + 8 * f := by
  apply three_classes (fun x => (ρ x).toAdd) _ (card_eq_of_onto ρ ho) (zero_fiber ρ) h10
  intro x y
  exact congrArg Multiplicative.toAdd (map_mul ρ x y)

end OddSpectrum.Paired

namespace OddSpectrum.Extension

abbrev K := ZMod 3

variable {V W H : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [Group H]

structure Elt (B : V →ₗ[K] V →ₗ[K] W) (h : V →ₗ[K] W) (ρ : H →* Multiplicative K) where
  v : V
  z : W
  g : H

theorem Elt.ext {B : V →ₗ[K] V →ₗ[K] W} {h : V →ₗ[K] W} {ρ : H →* Multiplicative K}
    {x y : Elt B h ρ} (hv : x.v = y.v) (hz : x.z = y.z) (hg : x.g = y.g) : x = y := by
  cases x
  cases y
  simp only [Elt.mk.injEq]
  exact ⟨hv, hz, hg⟩

variable (B : V →ₗ[K] V →ₗ[K] W) (h : V →ₗ[K] W) (ρ : H →* Multiplicative K)

def phase (b : H) : K := (ρ b).toAdd

theorem phase_mul (b c : H) : phase ρ (b * c) = phase ρ b + phase ρ c :=
  congrArg Multiplicative.toAdd (map_mul ρ b c)

theorem phase_one : phase ρ 1 = 0 :=
  congrArg Multiplicative.toAdd (map_one ρ)

def cross (v w : V) (a : K) : W := a • h w - B v w

theorem cross_left (v w u : V) (a b : K) :
    cross B h (v + w) u (a + b) = cross B h v u a + cross B h w u b := by
  simp only [cross, add_smul, map_add, LinearMap.add_apply]
  abel

theorem cross_right (v w u : V) (a : K) :
    cross B h v (w + u) a = cross B h v w a + cross B h v u a := by
  simp only [cross, smul_add, map_add]
  abel

instance : Group (Elt B h ρ) where
  mul x y := ⟨x.v + y.v, x.z + y.z + cross B h x.v y.v (phase ρ x.g), x.g * y.g⟩
  one := ⟨0, 0, 1⟩
  inv x := ⟨-x.v, -x.z - cross B h (-x.v) x.v (phase ρ x.g⁻¹), x.g⁻¹⟩
  mul_assoc x y z := by
    apply Elt.ext
    · exact add_assoc _ _ _
    · change x.z + y.z + cross B h x.v y.v (phase ρ x.g) + z.z +
        cross B h (x.v + y.v) z.v (phase ρ (x.g * y.g)) =
        x.z + (y.z + z.z + cross B h y.v z.v (phase ρ y.g)) +
        cross B h x.v (y.v + z.v) (phase ρ x.g)
      rw [phase_mul, cross_left, cross_right]
      abel
    · exact mul_assoc _ _ _
  one_mul x := by
    apply Elt.ext
    · exact zero_add _
    · change 0 + x.z + cross B h 0 x.v (phase ρ 1) = x.z
      rw [phase_one, cross, zero_smul, map_zero, LinearMap.zero_apply, sub_zero,
        zero_add, add_zero]
    · exact one_mul _
  mul_one x := by
    apply Elt.ext
    · exact add_zero _
    · change x.z + 0 + cross B h x.v 0 (phase ρ x.g) = x.z
      rw [cross, map_zero, smul_zero, map_zero, sub_zero, add_zero, add_zero]
    · exact mul_one _
  inv_mul_cancel x := by
    apply Elt.ext
    · exact neg_add_cancel _
    · change -x.z - cross B h (-x.v) x.v (phase ρ x.g⁻¹) + x.z +
        cross B h (-x.v) x.v (phase ρ x.g⁻¹) = 0
      abel
    · exact inv_mul_cancel _

def coords : Elt B h ρ ≃ V × W × H where
  toFun x := (x.v, x.z, x.g)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Finite V] [Finite W] [Finite H] : Finite (Elt B h ρ) :=
  Finite.of_equiv (V × W × H) (coords B h ρ).symm

theorem card : Nat.card (Elt B h ρ) = Nat.card V * (Nat.card W * Nat.card H) := by
  rw [Nat.card_congr (coords B h ρ), Nat.card_prod, Nat.card_prod]

def rho : Elt B h ρ →* Multiplicative K where
  toFun x := ρ x.g
  map_one' := map_one ρ
  map_mul' x y := map_mul ρ x.g y.g

def coord (x : Elt B h ρ) : K := (rho B h ρ x).toAdd

theorem coord_mul (x y : Elt B h ρ) :
    coord B h ρ (x * y) = coord B h ρ x + coord B h ρ y :=
  phase_mul ρ x.g y.g

theorem rho_onto (ho : Function.Surjective ρ) : Function.Surjective (rho B h ρ) := by
  intro a
  obtain ⟨b, hb⟩ := ho a
  exact ⟨⟨0, 0, b⟩, hb⟩

theorem skew (ha : ∀ x, B x x = 0) (v w : V) : B w v = -B v w := by
  have he := ha (w + v)
  rw [map_add B, LinearMap.add_apply, map_add, map_add, ha, ha, zero_add, add_zero] at he
  exact eq_neg_of_add_eq_zero_left he

theorem twice (z : W) : z + z = -z := by
  have he : ((1 : K) + 1) • z = (-1 : K) • z :=
    congrArg (fun a : K => a • z) (by decide)
  rw [add_smul, one_smul, neg_smul, one_smul] at he
  exact he

theorem cross_diff (ha : ∀ x, B x x = 0) (v w : V) (a b : K) :
    cross B h v w a - cross B h w v b = B v w + a • h w - b • h v := by
  rw [cross, cross, skew B ha v w]
  calc
    _ = -(B v w + B v w) + a • h w - b • h v := by abel
    _ = _ := by rw [twice, neg_neg]

theorem commute_iff (ha : ∀ x, B x x = 0) (x y : Elt B h ρ) :
    Commute x y ↔ Commute x.g y.g ∧
      B x.v y.v + (ρ x.g).toAdd • h y.v = (ρ y.g).toAdd • h x.v := by
  have eqc : (cross B h x.v y.v (phase ρ x.g) = cross B h y.v x.v (phase ρ y.g)) ↔
      B x.v y.v + (ρ x.g).toAdd • h y.v = (ρ y.g).toAdd • h x.v := by
    rw [← sub_eq_zero, cross_diff B h ha, sub_eq_zero]
    rfl
  constructor
  · intro e
    refine ⟨congrArg Elt.g e, eqc.mp ?_⟩
    have hz := congrArg Elt.z e
    change x.z + y.z + cross B h x.v y.v (phase ρ x.g) =
      y.z + x.z + cross B h y.v x.v (phase ρ y.g) at hz
    rw [add_comm y.z x.z] at hz
    exact add_left_cancel hz
  · rintro ⟨hg, hz⟩
    apply Elt.ext
    · exact add_comm _ _
    · exact congrArg₂ (· + ·) (add_comm x.z y.z) (eqc.mpr hz)
    · exact hg

theorem commute_zero (ha : ∀ x, B x x = 0) (a : K) (x y : Elt B h ρ)
    (hx : coord B h ρ x = a) (hy : coord B h ρ y = 0) :
    Commute x y ↔ Commute x.g y.g ∧ B x.v y.v + a • h y.v = 0 := by
  change (ρ x.g).toAdd = a at hx
  change (ρ y.g).toAdd = 0 at hy
  rw [commute_iff B h ρ ha, hx, hy, zero_smul]

def fiberEquiv (ha : ∀ x, B x x = 0) (a : K) :
    Paired.fiber (coord B h ρ) a 0 ≃
      Paired.fiber (fun x => (ρ x).toAdd) a 0 ×
      {p : V × V // B p.1 p.2 + a • h p.2 = 0} × (W × W) where
  toFun p :=
    let e := (commute_zero B h ρ ha a p.val.1 p.val.2
      p.property.2.1 p.property.2.2).mp p.property.1
    (⟨(p.val.1.g, p.val.2.g), e.1, p.property.2.1, p.property.2.2⟩,
      ⟨(p.val.1.v, p.val.2.v), e.2⟩, (p.val.1.z, p.val.2.z))
  invFun p :=
    let x : Elt B h ρ := ⟨p.2.1.val.1, p.2.2.1, p.1.val.1⟩
    let y : Elt B h ρ := ⟨p.2.1.val.2, p.2.2.2, p.1.val.2⟩
    ⟨(x, y), (commute_zero B h ρ ha a x y p.1.property.2.1 p.1.property.2.2).mpr
      ⟨p.1.property.1, p.2.1.property⟩, p.1.property.2.1, p.1.property.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

end OddSpectrum.Extension

namespace OddSpectrum.Extension

variable {V W H : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [Group H]
variable (B : V →ₗ[K] V →ₗ[K] W) (h : V →ₗ[K] W) (ρ : H →* Multiplicative K)

def shift (a : K) : MulAut (Elt B h ρ) where
  toFun x := ⟨x.v, x.z + a • h x.v, x.g⟩
  invFun x := ⟨x.v, x.z - a • h x.v, x.g⟩
  left_inv x := Elt.ext rfl (add_sub_cancel_right _ _) rfl
  right_inv x := Elt.ext rfl (sub_add_cancel _ _) rfl
  map_mul' x y := by
    apply Elt.ext
    · rfl
    · change x.z + y.z + cross B h x.v y.v (phase ρ x.g) + a • h (x.v + y.v) =
        x.z + a • h x.v + (y.z + a • h y.v) + cross B h x.v y.v (phase ρ x.g)
      rw [map_add, smul_add]
      abel
    · rfl

def shifts : Multiplicative K →* MulAut (Elt B h ρ) where
  toFun a := shift B h ρ a.toAdd
  map_one' := by
    apply MulEquiv.ext
    intro x
    refine Elt.ext rfl ?_ rfl
    change x.z + (0 : K) • h x.v = x.z
    rw [zero_smul, add_zero]
  map_mul' a b := by
    apply MulEquiv.ext
    intro x
    refine Elt.ext rfl ?_ rfl
    change x.z + (a.toAdd + b.toAdd) • h x.v =
      x.z + b.toAdd • h x.v + a.toAdd • h x.v
    rw [add_smul, add_comm (a.toAdd • h x.v), add_assoc]

theorem shift_cube : shift B h ρ 1 ^ 3 = 1 := by
  change shifts B h ρ (Multiplicative.ofAdd 1) ^ 3 = 1
  rw [← map_pow, show (Multiplicative.ofAdd (1 : K)) ^ 3 = 1 by decide, map_one]

theorem odd_card [Finite V] [Finite W] (ho : Odd (Nat.card H)) :
    Odd (Nat.card (Elt B h ρ)) := by
  have h3 : Odd (3 : ℕ) := by decide
  rw [card, Module.natCard_eq_pow_finrank (K := K) (V := V),
    Module.natCard_eq_pow_finrank (K := K) (V := W), Nat.card_zmod]
  exact h3.pow.mul (h3.pow.mul ho)

theorem noncomm (ha : ∀ x, B x x = 0) (hsurj : Function.Surjective ρ)
    (hne : B ≠ 0 ∨ h ≠ 0) : ∃ x y : Elt B h ρ, x * y ≠ y * x := by
  by_contra! hall
  have hz (b : H) (v w : V) : B v w + phase ρ b • h w = 0 :=
    ((commute_zero B h ρ ha (phase ρ b) ⟨v, 0, b⟩ ⟨w, 0, 1⟩ rfl (phase_one ρ)).mp
      (hall _ _)).2
  rcases hne with hb | hh
  · apply hb
    apply LinearMap.ext
    intro v
    apply LinearMap.ext
    intro w
    have he := hz 1 v w
    rw [phase_one, zero_smul, add_zero] at he
    exact he
  · apply hh
    apply LinearMap.ext
    intro w
    obtain ⟨b, hb⟩ := hsurj (Multiplicative.ofAdd 1)
    have he := hz b 0 w
    have hb' : phase ρ b = 1 := congrArg Multiplicative.toAdd hb
    rw [hb', one_smul, map_zero, LinearMap.zero_apply, zero_add] at he
    exact he

end OddSpectrum.Extension

namespace OddSpectrum.Orthog

open scoped Classical

abbrev K := ZMod 3

variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

theorem fiber_card (L : Module.Dual K V) (hL : L ≠ 0) (c : K) :
    3 * Nat.card {x : V // L x + c = 0} = Nat.card V := by
  obtain ⟨v, hv⟩ : ∃ v, L v ≠ 0 := by
    by_contra! hf
    exact hL (LinearMap.ext hf)
  let u := (L v)⁻¹ • v
  have hu : L u = 1 := by
    unfold u
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv]
  let e : K × {x : V // L x + c = 0} ≃ V :=
    { toFun := fun z => z.2.val + z.1 • u
      invFun := fun x => (L x + c, ⟨x - (L x + c) • u, by
        rw [map_sub, map_smul, hu, smul_eq_mul, mul_one]
        abel⟩)
      left_inv := by
        rintro ⟨a, x⟩
        have he : L (x.val + a • u) + c = a := by
          rw [map_add, map_smul, hu, smul_eq_mul, mul_one, add_right_comm, x.property, zero_add]
        apply Prod.ext
        · exact he
        · apply Subtype.ext
          change x.val + a • u - (L (x.val + a • u) + c) • u = x.val
          rw [he, add_sub_cancel_right]
      right_inv := fun x => sub_add_cancel x ((L x + c) • u) }
  have hc : Nat.card K = 3 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  rw [← Nat.card_congr e, Nat.card_prod, hc]

def weight (x : K) : ℤ := 3 * (if x = 0 then 1 else 0) - 1

theorem sum_indicator {X : Type*} [Fintype X] (p : X → Prop) [DecidablePred p] :
    (∑ x, if p x then (1 : ℤ) else 0) = (Nat.card {x : X // p x} : ℤ) := by
  rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem sum_nonzero [Fintype V] (L : Module.Dual K V) (hL : L ≠ 0) (c : K) :
    ∑ x, weight (L x + c) = 0 := by
  simp only [weight, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_indicator,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ← Nat.card_eq_fintype_card]
  apply sub_eq_zero.mpr
  exact_mod_cast fiber_card L hL c

noncomputable def dualEquiv (V : Type*) [AddCommGroup V] [Module K V] [Finite V] :
    V ≃ Module.Dual K V :=
  (Module.Basis.ofVectorSpace K V).toDualEquiv.toEquiv

theorem sum_dual [Finite W] [Fintype (Module.Dual K W)] (z : W) :
    (∑ ξ : Module.Dual K W, weight (ξ z)) =
      2 * (Nat.card W : ℤ) * (if z = 0 then 1 else 0) := by
  by_cases hz : z = 0
  · subst z
    have he := Nat.card_congr (dualEquiv W)
    simp only [map_zero, weight, ite_true, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Nat.card_eq_fintype_card, ← he]
    ring
  rw [ite_eq_right hz, mul_zero]
  have hne : Module.Dual.eval K W z ≠ 0 :=
    (Module.eval_apply_eq_zero_iff K z).not.mpr hz
  simpa only [Module.Dual.eval_apply, add_zero] using sum_nonzero (Module.Dual.eval K W z) hne 0

abbrev Pencil (V W : Type*) [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] :=
  V →ₗ[K] V →ₗ[K] W

def radical (B : Pencil V W) (ξ : Module.Dual K W) : Submodule K V :=
  { carrier := {w | ∀ v, ξ (B v w) = 0},
    zero_mem' := fun v => by rw [map_zero, map_zero], add_mem' := fun hx hy v => by
      rw [map_add, map_add, hx v, hy v, zero_add],
    smul_mem' := fun _ _ hx v => by rw [map_smul, map_smul, hx v, smul_zero] }

theorem mem_radical (B : Pencil V W) (ξ : Module.Dual K W) (w : V) :
    w ∈ radical B ξ ↔ ∀ v, ξ (B v w) = 0 :=
  Iff.rfl

noncomputable def contribution (B : Pencil V W) (h : V →ₗ[K] W) (a : K)
    (ξ : Module.Dual K W) : ℕ :=
  if ∀ w ∈ radical B ξ, a * ξ (h w) = 0 then Nat.card (radical B ξ) else 0

theorem point_sum [Fintype V] (B : Pencil V W) (h : V →ₗ[K] W) (a : K)
    (ξ : Module.Dual K W) (w : V) :
    (∑ v : V, weight (ξ (B v w + a • h w))) =
      if w ∈ radical B ξ then (Nat.card V : ℤ) * weight (a * ξ (h w)) else 0 := by
  simp only [map_add, map_smul, smul_eq_mul]
  by_cases hw : w ∈ radical B ξ
  · have hz : ∀ v, ξ (B v w) = 0 := hw
    simp only [hz, zero_add, ite_eq_left hw, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  rw [ite_eq_right hw]
  let L : Module.Dual K V := ξ.comp (B.flip w)
  have hL : L ≠ 0 := by
    intro hl
    apply hw
    intro v
    change L v = 0
    rw [hl]
    rfl
  exact sum_nonzero L hL (a * ξ (h w))

theorem on_radical (B : Pencil V W) (h : V →ₗ[K] W) (a : K)
    (ξ : Module.Dual K W) [Fintype (radical B ξ)] :
    (∑ w : radical B ξ, weight (a * ξ (h w.val))) =
      2 * (contribution B h a ξ : ℤ) := by
  by_cases hc : ∀ w ∈ radical B ξ, a * ξ (h w) = 0
  · have hz (w : radical B ξ) : a * ξ (h w.val) = 0 := hc _ w.property
    simp only [contribution, ite_eq_left hc, hz, weight, ite_true, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
    ring
  let L : Module.Dual K (radical B ξ) := (a • (ξ.comp h)).comp (radical B ξ).subtype
  have hL : L ≠ 0 := by
    intro hl
    apply hc
    intro w hw
    change L ⟨w, hw⟩ = 0
    rw [hl]
    rfl
  rw [contribution, ite_eq_right hc, Nat.cast_zero, mul_zero]
  have hz := sum_nonzero L hL 0
  simp only [add_zero] at hz
  exact hz

theorem fixed_sum [Fintype V] (B : Pencil V W) (h : V →ₗ[K] W) (a : K)
    (ξ : Module.Dual K W) :
    (∑ p : V × V, weight (ξ (B p.1 p.2 + a • h p.2))) =
      (Nat.card V : ℤ) * (2 * (contribution B h a ξ : ℤ)) := by
  rw [Fintype.sum_prod_type_right]
  simp_rw [point_sum]
  let : Fintype (radical B ξ) := Fintype.ofFinite (radical B ξ)
  rw [← Finset.sum_filter]
  have hs : ∀ w, w ∈ Finset.univ.filter (fun x => x ∈ radical B ξ) ↔ w ∈ radical B ξ := by
    simp
  rw [Finset.sum_subtype _ hs, ← Finset.mul_sum, on_radical]

noncomputable abbrev dualFintype (W : Type*) [AddCommGroup W] [Module K W] [Finite W] :
    Fintype (Module.Dual K W) := by
  letI : Fintype W := Fintype.ofFinite W
  exact Fintype.ofEquiv W (dualEquiv W)

noncomputable def mass [Finite W] (B : Pencil V W) (h : V →ₗ[K] W) (a : K) : ℕ :=
  letI : Fintype (Module.Dual K W) := dualFintype W
  ∑ ξ : Module.Dual K W, contribution B h a ξ

theorem mass_reindex [Finite W] {I : Type*} [Fintype I]
    (e : I ≃ Module.Dual K W) (B : Pencil V W) (h : V →ₗ[K] W) (a : K) :
    mass B h a = ∑ i, contribution B h a (e i) := by
  let : Fintype (Module.Dual K W) := dualFintype W
  exact (Fintype.sum_equiv e _ (contribution B h a) fun i => rfl).symm

theorem mass_zero [Finite W] {I : Type*} [Fintype I] (e : I ≃ Module.Dual K W)
    (B : Pencil V W) (h : V →ₗ[K] W) :
    mass B h 0 = ∑ i, Nat.card (radical B (e i)) := by
  rw [mass_reindex e]
  simp [contribution]

theorem mass_one [Finite W] {I : Type*} [Fintype I] (e : I ≃ Module.Dual K W)
    (B : Pencil V W) (h : V →ₗ[K] W) :
    mass B h 1 = ∑ i, if ∀ w ∈ radical B (e i), e i (h w) = 0 then
      Nat.card (radical B (e i)) else 0 := by
  rw [mass_reindex e]
  simp only [contribution, one_mul]

theorem radical_card [Finite V] (B : Pencil V W) (ξ : Module.Dual K W) :
    Nat.card (radical B ξ) = 3 ^ Module.finrank K (radical B ξ) := by
  rw [Module.natCard_eq_pow_finrank (K := K), Nat.card_zmod]

theorem count [Finite V] [Finite W] (B : Pencil V W) (h : V →ₗ[K] W) (a : K) :
    Nat.card W * Nat.card {p : V × V // B p.1 p.2 + a • h p.2 = 0} =
      Nat.card V * mass B h a := by
  let : Fintype V := Fintype.ofFinite V
  let : Fintype (Module.Dual K W) := dualFintype W
  let f := fun p : V × V => B p.1 p.2 + a • h p.2
  have htwo : (2 : ℤ) * ((Nat.card W : ℤ) * Nat.card {p : V × V // f p = 0}) =
      2 * ((Nat.card V : ℤ) * mass B h a) := by
    calc
      _ = ∑ p : V × V, ∑ ξ : Module.Dual K W, weight (ξ (f p)) := by
        simp_rw [sum_dual]
        rw [← Finset.mul_sum, sum_indicator, mul_assoc]
      _ = ∑ ξ : Module.Dual K W, ∑ p : V × V, weight (ξ (B p.1 p.2 + a • h p.2)) :=
        Finset.sum_comm
      _ = _ := by
        simp_rw [fixed_sum]
        rw [← Finset.mul_sum, ← Finset.mul_sum, ← Nat.cast_sum]
        unfold mass
        ring
  have he := mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) htwo
  exact_mod_cast he

end OddSpectrum.Orthog

namespace OddSpectrum.Combine

open Orthog

variable {V W G H : Type*}
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [Group G] [Group H] [Finite V] [Finite W] [Finite H]

theorem classes (B : Pencil V W) (h : V →ₗ[K] W)
    (ρ : H →* Multiplicative K) (ho : Function.Surjective ρ)
    (π : G → K) (hm : ∀ x y, π (x * y) = π x + π y)
    (coords : G ≃ V × W × H)
    (e0 : Paired.fiber π 0 0 ≃ Paired.fiber (fun x => (ρ x).toAdd) 0 0 ×
      {p : V × V // B p.1 p.2 + (0 : K) • h p.2 = 0} × (W × W))
    (e1 : Paired.fiber π 1 0 ≃ Paired.fiber (fun x => (ρ x).toAdd) 1 0 ×
      {p : V × V // B p.1 p.2 + (1 : K) • h p.2 = 0} × (W × W))
    {s f : ℕ} (hs : Nat.card (ConjClasses ρ.ker) = s)
    (hf : Nat.card (Paired.fiber (fun x => (ρ x).toAdd) 1 0) = Nat.card ρ.ker * f) :
    3 * Nat.card (ConjClasses G) = s * mass B h 0 + 8 * f * mass B h 1 := by
  let : Finite G := Finite.of_equiv (V × W × H) coords.symm
  have hg : Nat.card G = 3 * (Nat.card ρ.ker * Nat.card V * Nat.card W) := by
    rw [Nat.card_congr coords, Nat.card_prod, Nat.card_prod, Paired.card_eq_of_onto ρ ho]
    ring
  have liftCount (a : K) (u : ℕ)
      (e : Paired.fiber π a 0 ≃ Paired.fiber (fun x => (ρ x).toAdd) a 0 ×
        {p : V × V // B p.1 p.2 + a • h p.2 = 0} × (W × W))
      (hu : Nat.card (Paired.fiber (fun x => (ρ x).toAdd) a 0) = Nat.card ρ.ker * u) :
      Nat.card (Paired.fiber π a 0) =
        (Nat.card ρ.ker * Nat.card V * Nat.card W) * (u * mass B h a) := by
    rw [Nat.card_congr e, Nat.card_prod, Nat.card_prod, Nat.card_prod, hu]
    calc
      _ = (Nat.card ρ.ker * u * Nat.card W) *
          (Nat.card W * Nat.card {p : V × V // B p.1 p.2 + a • h p.2 = 0}) := by ring
      _ = _ := by
        rw [Orthog.count B h a]
        ring
  have h0 : Nat.card (Paired.fiber (fun x => (ρ x).toAdd) 0 0) = Nat.card ρ.ker * s := by
    rw [Paired.zero_fiber ρ, hs]
  simpa only [mul_assoc] using
    Paired.three_classes π hm hg (liftCount 0 s e0 h0) (liftCount 1 f e1 hf)

end OddSpectrum.Combine

namespace OddSpectrum.Extension

variable {V W H : Type*}
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [Group H]
variable [Finite V] [Finite W] [Finite H]

theorem three_classes (B : V →ₗ[K] V →ₗ[K] W) (h : V →ₗ[K] W) (ρ : H →* Multiplicative K)
    (ha : ∀ v, B v v = 0) (ho : Function.Surjective ρ)
    {s f : ℕ} (hs : Nat.card (ConjClasses ρ.ker) = s)
    (hf : Nat.card (Paired.fiber (fun x => (ρ x).toAdd) 1 0) = Nat.card ρ.ker * f) :
    3 * Nat.card (ConjClasses (Elt B h ρ)) =
      s * Orthog.mass B h 0 + 8 * f * Orthog.mass B h 1 :=
  Combine.classes B h ρ ho (coord B h ρ) (coord_mul B h ρ) (coords B h ρ)
    (fiberEquiv B h ρ ha 0) (fiberEquiv B h ρ ha 1) hs hf

end OddSpectrum.Extension

namespace OddSpectrum

private def conjClassesEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    ConjClasses G ≃ ConjClasses H where
  toFun := ConjClasses.map e.toMonoidHom
  invFun := ConjClasses.map e.symm.toMonoidHom
  left_inv x := by
    obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective x
    exact congrArg ConjClasses.mk (e.symm_apply_apply g)
  right_inv x := by
    obtain ⟨h, rfl⟩ := ConjClasses.mk_surjective x
    exact congrArg ConjClasses.mk (e.apply_symm_apply h)

private theorem hasCount_of_aux {V W H : Type} [AddCommGroup V] [Module (ZMod 3) V]
    [AddCommGroup W] [Module (ZMod 3) W] [Group H]
    [Finite V] [Finite W] [Finite H]
    (B : V →ₗ[ZMod 3] V →ₗ[ZMod 3] W) (h : V →ₗ[ZMod 3] W)
    (ha : ∀ v, B v v = 0) (hne : B ≠ 0 ∨ h ≠ 0)
    (ρ : H →* Multiplicative (ZMod 3)) (ho : Function.Surjective ρ)
    (hodd : Odd (Nat.card H))
    {s f : ℕ} (hs : Nat.card (ConjClasses ρ.ker) = s)
    (hf : Nat.card (Paired.fiber (fun x => (ρ x).toAdd) 1 0) = Nat.card ρ.ker * f)
    {t : ℕ} (ht : 3 * t = s * Orthog.mass B h 0 + 8 * f * Orthog.mass B h 1) :
    HasCount t := by
  refine ⟨Extension.Elt B h ρ, inferInstance, inferInstance,
    Extension.odd_card B h ρ hodd,
    Extension.noncomm B h ρ ha ho hne, ?_⟩
  have h3 := Extension.three_classes B h ρ ha ho hs hf
  omega

private theorem hasCount_of_aux_extra {V W H : Type} [AddCommGroup V] [Module (ZMod 3) V]
    [AddCommGroup W] [Module (ZMod 3) W] [Group H]
    [Finite V] [Finite W] [Finite H]
    (B : V →ₗ[ZMod 3] V →ₗ[ZMod 3] W) (u : W) (hu : u ≠ 0)
    (ha : ∀ v, B v v = 0)
    (ρ : H →* Multiplicative (ZMod 3)) (ho : Function.Surjective ρ)
    (hodd : Odd (Nat.card H))
    {s f : ℕ} (hs : Nat.card (ConjClasses ρ.ker) = s)
    (hf : Nat.card (Paired.fiber (fun x => (ρ x).toAdd) 1 0) = Nat.card ρ.ker * f)
    {A B0 : ℕ} (hA : Orthog.mass B 0 0 = A)
    (hB0 : (letI := Orthog.dualFintype W; ∑ ξ : Module.Dual (ZMod 3) W,
            if ξ u = 0 then Nat.card (Orthog.radical B ξ) else 0) = B0) :
    HasCount (s * A + 8 * f * B0) := by
  let B' : (V × ZMod 3) →ₗ[ZMod 3] (V × ZMod 3) →ₗ[ZMod 3] W :=
    { toFun := fun p => (B p.1).comp (LinearMap.fst (ZMod 3) V (ZMod 3))
      map_add' := fun p q => by
        apply LinearMap.ext
        intro r
        exact LinearMap.add_apply (B p.1) (B q.1) r.1 ▸ congrArg (fun f => f r.1) (map_add B p.1 q.1)
      map_smul' := fun c p => by
        apply LinearMap.ext
        intro r
        exact congrArg (fun f => f r.1) (map_smul B c p.1) }
  let h' : (V × ZMod 3) →ₗ[ZMod 3] W :=
    LinearMap.smulRight (LinearMap.snd (ZMod 3) V (ZMod 3)) u
  have ha' : ∀ p : V × ZMod 3, B' p p = 0 := fun p => ha p.1
  have hne' : B' ≠ 0 ∨ h' ≠ 0 := Or.inr fun hz => by
    have h0 := congrArg (fun g => g (0, (1 : ZMod 3))) hz
    simp only [h', LinearMap.smulRight_apply, LinearMap.snd_apply, one_smul,
      LinearMap.zero_apply] at h0
    exact hu h0
  have hrad (ξ : Module.Dual (ZMod 3) W) :
      Nat.card (Orthog.radical B' ξ) = Nat.card (Orthog.radical B ξ) * 3 := by
    let e : Orthog.radical B' ξ ≃ Orthog.radical B ξ × ZMod 3 :=
      { toFun := fun p => (⟨p.val.1, fun v => p.property (v, 0)⟩, p.val.2)
        invFun := fun q => ⟨(q.1.val, q.2), fun r => q.1.property r.1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_prod, Nat.card_zmod]
  have hmass0 : Orthog.mass B' h' 0 = 3 * A := by
    let : Fintype (Module.Dual (ZMod 3) W) := Orthog.dualFintype W
    rw [← hA]
    unfold Orthog.mass
    have hterm : ∀ ξ : Module.Dual (ZMod 3) W,
        Orthog.contribution B' h' 0 ξ = 3 * Orthog.contribution B 0 0 ξ := by
      intro ξ
      simp only [Orthog.contribution, zero_mul, implies_true, ite_true, hrad, mul_comm]
    simp_rw [hterm, ← Finset.mul_sum]
  have hmass1 : Orthog.mass B' h' 1 = 3 * B0 := by
    let : Fintype (Module.Dual (ZMod 3) W) := Orthog.dualFintype W
    rw [← hB0]
    unfold Orthog.mass
    have hterm : ∀ ξ : Module.Dual (ZMod 3) W,
        Orthog.contribution B' h' 1 ξ =
          3 * (if ξ u = 0 then Nat.card (Orthog.radical B ξ) else 0) := by
      intro ξ
      have hiff : (∀ w ∈ Orthog.radical B' ξ, (1 : ZMod 3) * ξ (h' w) = 0) ↔ ξ u = 0 := by
        constructor
        · intro hall
          have hmem : ((0 : V), (1 : ZMod 3)) ∈ Orthog.radical B' ξ := fun r => by
            change ξ (B r.1 0) = 0
            rw [map_zero, map_zero]
          have h1 := hall _ hmem
          simpa [h'] using h1
        · intro hxu w _
          simp only [h', LinearMap.smulRight_apply, LinearMap.snd_apply, map_smul,
            smul_eq_mul, hxu, mul_zero]
      unfold Orthog.contribution
      by_cases hxu : ξ u = 0
      · rw [ite_eq_left (hiff.mpr hxu), ite_eq_left hxu, hrad, mul_comm]
      · rw [ite_eq_right (fun h => hxu (hiff.mp h)), ite_eq_right hxu, mul_zero]
    simp_rw [hterm, ← Finset.mul_sum]
  refine hasCount_of_aux B' h' ha' hne' ρ ho hodd hs hf ?_
  rw [hmass0, hmass1]
  ring

private theorem prime_aux_exists (m f : ℕ) (hm : Odd m) (hf : Odd f) (hlt : 3 * f < m)
    (hq : (1 + 3 * f * (m - 3 * f)).Prime) :
    ∃ (H : Type) (_ : Group H) (_ : Finite H) (ρ : H →* Multiplicative (ZMod 3)),
      Function.Surjective ρ ∧
      Odd (Nat.card H) ∧
      Nat.card (ConjClasses ρ.ker) = 3 * m - 8 * f ∧
      Nat.card (Paired.fiber (fun x => (ρ x).toAdd) 1 0) = Nat.card ρ.ker * f := by
  let q := 1 + 3 * f * (m - 3 * f)
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨D, hD⟩ := Frobenius.complement q (3 * f) (m - 3 * f) rfl
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := D)
  have hfpos : 0 < f := hf.pos
  let n := 3 * f
  let : NeZero n := ⟨by omega⟩
  let powHom : ℤ →+ Additive D :=
    { toFun := fun k => Additive.ofMul (g ^ k)
      map_zero' := zpow_zero g
      map_add' := fun a b => zpow_add g a b }
  have hpow_n : powHom (n : ℤ) = 0 := by
    change Additive.ofMul (g ^ (n : ℤ)) = Additive.ofMul (1 : D)
    apply congrArg Additive.ofMul
    rw [zpow_natCast, show n = orderOf g by rw [hg, hD], pow_orderOf_eq_one]
  let ψAdd : ZMod n →+ Additive D := ZMod.lift n ⟨powHom, hpow_n⟩
  let ψ : Multiplicative (ZMod n) →* D :=
    { toFun := fun x => Additive.toMul (ψAdd x.toAdd)
      map_one' := ψAdd.map_zero
      map_mul' := fun x y => ψAdd.map_add x.toAdd y.toAdd }
  have hψ_val (x : ZMod n) : ψ (Multiplicative.ofAdd x) = g ^ x.val := by
    have hx : ((x.val : ℤ) : ZMod n) = x := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    calc ψ (Multiplicative.ofAdd x)
        = Additive.toMul (ZMod.lift n ⟨powHom, hpow_n⟩ ((x.val : ℤ) : ZMod n)) := by
            rw [hx]; rfl
      _ = Additive.toMul (powHom (x.val : ℤ)) := by rw [ZMod.lift_coe]
      _ = g ^ x.val := zpow_natCast g x.val
  have hinj : Function.Injective ψ := by
    intro x y hxy
    have h1 : ψ (x * y⁻¹) = 1 := by
      rw [map_mul, map_inv, hxy, mul_inv_cancel]
    have hpow1 : g ^ (x * y⁻¹).toAdd.val = 1 := by
      rw [← hψ_val (x * y⁻¹).toAdd]
      exact h1
    have hord : orderOf g = n := hg.trans hD
    have hdvd : n ∣ (x * y⁻¹).toAdd.val := by
      have hdvd0 : orderOf g ∣ (x * y⁻¹).toAdd.val := orderOf_dvd_iff_pow_eq_one.mpr hpow1
      rwa [hord] at hdvd0
    have hval0 : (x * y⁻¹).toAdd.val = 0 :=
      Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt _)
    have hz : (x * y⁻¹).toAdd = 0 := (ZMod.val_eq_zero _).mp hval0
    have hxy1 : x * y⁻¹ = 1 := hz
    exact mul_inv_eq_one.mp hxy1
  let : Fintype D := Fintype.ofFinite D
  have hbij : Function.Bijective ψ :=
    (Fintype.bijective_iff_injective_and_card ψ).mpr ⟨hinj, by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
      change Nat.card (ZMod n) = Nat.card D
      rw [Nat.card_zmod, hD]⟩
  let e : Multiplicative (ZMod n) ≃* D := MulEquiv.ofBijective ψ hbij
  let cast3 : Multiplicative (ZMod n) →* Multiplicative (ZMod 3) :=
    { toFun := fun x => Multiplicative.ofAdd (ZMod.castHom (dvd_mul_right 3 f) (ZMod 3) x.toAdd)
      map_one' := map_zero (ZMod.castHom (dvd_mul_right 3 f) (ZMod 3))
      map_mul' := fun x y => map_add (ZMod.castHom (dvd_mul_right 3 f) (ZMod 3)) x.toAdd y.toAdd }
  let πD : D →* Multiplicative (ZMod 3) := cast3.comp e.symm.toMonoidHom
  have hπD_surj : Function.Surjective πD := by
    intro c
    refine ⟨e (Multiplicative.ofAdd (c.toAdd.val : ZMod n)), ?_⟩
    change cast3 (e.symm (e (Multiplicative.ofAdd (c.toAdd.val : ZMod n)))) = c
    rw [e.symm_apply_apply]
    change Multiplicative.ofAdd
      (ZMod.castHom (dvd_mul_right 3 f) (ZMod 3) (c.toAdd.val : ZMod n)) = c
    rw [map_natCast, ZMod.natCast_zmod_val]
    rfl
  let proj : Frobenius.Aff D →* D :=
    { toFun := fun x => x.a
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let ρ : Frobenius.Aff D →* Multiplicative (ZMod 3) := πD.comp proj
  have hρ_surj : Function.Surjective ρ := by
    intro c
    obtain ⟨d, hd⟩ := hπD_surj c
    exact ⟨⟨0, d⟩, hd⟩
  have hfinAff : Finite (Frobenius.Aff D) :=
    Finite.of_equiv (ZMod q × D) (Frobenius.coords D).symm
  have hodd_q : Odd q := by
    rw [Nat.odd_iff] at hm hf ⊢
    change (1 + 3 * f * (m - 3 * f)) % 2 = 1
    have heven : (m - 3 * f) % 2 = 0 := by omega
    rw [Nat.add_mod, Nat.mul_mod, heven]
    simp
  have hodd_aff : Odd (Nat.card (Frobenius.Aff D)) := by
    rw [Frobenius.aff_card, Nat.card_eq_fintype_card, ZMod.card, hD]
    exact hodd_q.mul ((by decide : Odd 3).mul hf)
  let D0 : Subgroup (ZMod q)ˣ := πD.ker.map D.subtype
  have mem_D0 {u : (ZMod q)ˣ} : u ∈ D0 ↔ ∃ h : u ∈ D, πD ⟨u, h⟩ = 1 := by
    simp only [D0, Subgroup.mem_map, Subgroup.coe_subtype, MonoidHom.mem_ker]
    constructor
    · rintro ⟨⟨v, hv⟩, hker, rfl⟩
      exact ⟨hv, hker⟩
    · rintro ⟨hv, hker⟩
      exact ⟨⟨u, hv⟩, hker, rfl⟩
  have hkerD_card : Nat.card πD.ker = f := by
    have h3f := Paired.card_eq_of_onto πD hπD_surj
    omega
  have hD0_card : Nat.card D0 = f := by
    have heq : Nat.card πD.ker = Nat.card D0 :=
      Nat.card_congr
        { toFun := fun a => ⟨a.val.val, mem_D0.mpr ⟨a.val.property, a.property⟩⟩
          invFun := fun b =>
            let hb := mem_D0.mp b.property
            ⟨⟨b.val, hb.1⟩, hb.2⟩
          left_inv := fun a => by cases a; rfl
          right_inv := fun b => by cases b; rfl }
    exact heq.symm.trans hkerD_card
  let kerEquiv : ρ.ker ≃* Frobenius.Aff D0 :=
    { toFun := fun x => ⟨x.val.x, ⟨x.val.a.val, mem_D0.mpr ⟨x.val.a.property, x.property⟩⟩⟩
      invFun := fun y =>
        let hy := mem_D0.mp y.a.property
        ⟨⟨y.x, ⟨y.a.val, hy.1⟩⟩, hy.2⟩
      left_inv := fun x => by cases x; rfl
      right_inv := fun y => by cases y; rfl
      map_mul' := fun _ _ => rfl }
  have hker_conj : Nat.card (ConjClasses ρ.ker) = 3 * m - 8 * f := by
    rw [Nat.card_congr (conjClassesEquiv kerEquiv)]
    have hqcard : Nat.card (ZMod q) = 1 + f * (3 * (m - 3 * f)) := by
      rw [Nat.card_eq_fintype_card, ZMod.card]
      change 1 + 3 * f * (m - 3 * f) = _
      ring
    rw [Frobenius.class_card D0 hD0_card hqcard]
    omega
  have hker_card : Nat.card ρ.ker = q * f := by
    rw [Nat.card_congr kerEquiv.toEquiv, Frobenius.aff_card, hD0_card,
      Nat.card_eq_fintype_card, ZMod.card]
  have hne1 {a : D} (ha : (πD a).toAdd = 1) : a ≠ 1 := by
    intro h1
    subst h1
    rw [map_one] at ha
    exact absurd ha (by decide)
  let fibEquiv : Paired.fiber (fun x : Frobenius.Aff D => (ρ x).toAdd) 1 0 ≃
      {a : D // (πD a).toAdd = 1} × {b : D // (πD b).toAdd = 0} × ZMod q :=
    { toFun := fun p => (⟨p.val.1.a, p.property.2.1⟩, ⟨p.val.2.a, p.property.2.2⟩, p.val.1.x)
      invFun := fun z =>
        let a := z.1.val
        let b := z.2.1.val
        let x := z.2.2
        let y := (1 - b.val.val) * x / (1 - a.val.val)
        ⟨(⟨x, a⟩, ⟨y, b⟩),
          (Frobenius.commute_iff D ⟨x, a⟩ ⟨y, b⟩).mpr
            (mul_div_cancel₀ ((1 - b.val.val) * x)
              (Frobenius.coeff_ne D a (hne1 z.1.property))).symm,
          z.1.property, z.2.1.property⟩
      left_inv := fun ⟨⟨⟨x, a⟩, ⟨y, b⟩⟩, hcomm, ha, hb⟩ => by
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · have hc := (Frobenius.commute_iff D ⟨x, a⟩ ⟨y, b⟩).mp hcomm
          have hcoeff := Frobenius.coeff_ne D a (hne1 ha)
          dsimp only
          congr 1
          rw [hc, mul_div_cancel_left₀ y hcoeff]
      right_inv := fun _ => rfl }
  have hcard0 : Nat.card {b : D // (πD b).toAdd = 0} = f := by
    have heq : {b : D // (πD b).toAdd = 0} ≃ πD.ker :=
      { toFun := fun b => ⟨b.val, b.property⟩
        invFun := fun b => ⟨b.val, b.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact (Nat.card_congr heq).trans hkerD_card
  have hcard1 : Nat.card {a : D // (πD a).toAdd = 1} = f := by
    obtain ⟨a0, ha0⟩ := hπD_surj (Multiplicative.ofAdd 1)
    have heq : πD.ker ≃ {a : D // (πD a).toAdd = 1} :=
      { toFun := fun k => ⟨a0 * k.val, by
          rw [map_mul, ha0, k.property, mul_one]
          rfl⟩
        invFun := fun a => ⟨a0⁻¹ * a.val, by
          change πD (a0⁻¹ * a.val) = 1
          rw [map_mul, map_inv, ha0]
          have ha' : πD a.val = Multiplicative.ofAdd 1 := a.property
          rw [ha', inv_mul_cancel]⟩
        left_inv := fun k => Subtype.ext (inv_mul_cancel_left a0 k.val)
        right_inv := fun a => Subtype.ext (mul_inv_cancel_left a0 a.val) }
    exact (Nat.card_congr heq.symm).trans hkerD_card
  have hfib10 : Nat.card (Paired.fiber (fun x : Frobenius.Aff D => (ρ x).toAdd) 1 0) =
      Nat.card ρ.ker * f := by
    rw [Nat.card_congr fibEquiv, Nat.card_prod, Nat.card_prod, hcard1, hcard0,
      Nat.card_eq_fintype_card, ZMod.card, hker_card]
    ring
  exact ⟨Frobenius.Aff D, inferInstance, hfinAff, ρ, hρ_surj, hodd_aff, hker_conj, hfib10⟩

theorem hasCount_prime_aux {V W : Type} [AddCommGroup V] [Module (ZMod 3) V]
    [AddCommGroup W] [Module (ZMod 3) W] [Finite V] [Finite W]
    (B : V →ₗ[ZMod 3] V →ₗ[ZMod 3] W) (h : V →ₗ[ZMod 3] W)
    (ha : ∀ v, B v v = 0) (hne : B ≠ 0 ∨ h ≠ 0)
    (m f : ℕ) (hm : Odd m) (hf : Odd f) (hlt : 3 * f < m)
    (hq : (1 + 3 * f * (m - 3 * f)).Prime)
    {A F : ℕ} (hA : Orthog.mass B h 0 = A) (hF : Orthog.mass B h 1 = F)
    {t : ℕ} (ht : 3 * t = (3 * m - 8 * f) * A + 8 * f * F) :
    HasCount t := by
  obtain ⟨H, hG, hfin, ρ, hsurj, hodd, hs, hf10⟩ := prime_aux_exists m f hm hf hlt hq
  exact hasCount_of_aux B h ha hne ρ hsurj hodd hs hf10 (by rw [hA, hF]; exact ht)

theorem hasCount_prime_aux_central {V W : Type} [AddCommGroup V] [Module (ZMod 3) V]
    [AddCommGroup W] [Module (ZMod 3) W] [Finite V] [Finite W]
    (B : V →ₗ[ZMod 3] V →ₗ[ZMod 3] W) (h : V →ₗ[ZMod 3] W)
    (ha : ∀ v, B v v = 0) (hne : B ≠ 0 ∨ h ≠ 0)
    (m f : ℕ) (hm : Odd m) (hf : Odd f) (hlt : 3 * f < m)
    (hq : (1 + 3 * f * (m - 3 * f)).Prime)
    {A J : ℕ} (hA : Orthog.mass B h 0 = A) (hJ : Orthog.mass B h 1 + 18 * J = A)
    {t : ℕ} (ht : t + 48 * f * J = m * A) :
    HasCount t := by
  refine hasCount_prime_aux B h ha hne m f hm hf hlt hq hA rfl ?_
  have hle : 8 * f ≤ 3 * m := by omega
  have hmul : (3 * m - 8 * f) * A + 8 * f * A = 3 * m * A := by
    rw [← add_mul, Nat.sub_add_cancel hle]
  have hcomb : 3 * t + 144 * f * J =
      (3 * m - 8 * f) * A + 8 * f * Orthog.mass B h 1 + 144 * f * J := by
    calc 3 * t + 144 * f * J
        = 3 * (t + 48 * f * J) := by ring
      _ = 3 * (m * A) := by rw [ht]
      _ = 3 * m * A := by ring
      _ = (3 * m - 8 * f) * A + 8 * f * A := hmul.symm
      _ = (3 * m - 8 * f) * A + 8 * f * (Orthog.mass B h 1 + 18 * J) := by rw [← hJ]
      _ = (3 * m - 8 * f) * A + 8 * f * Orthog.mass B h 1 + 144 * f * J := by ring
  exact Nat.add_right_cancel hcomb

theorem hasCount_prime_aux_extra {V W : Type} [AddCommGroup V] [Module (ZMod 3) V]
    [AddCommGroup W] [Module (ZMod 3) W] [Finite V] [Finite W]
    (B : V →ₗ[ZMod 3] V →ₗ[ZMod 3] W) (u : W) (hu : u ≠ 0)
    (ha : ∀ v, B v v = 0)
    (m f : ℕ) (hm : Odd m) (hf : Odd f) (hlt : 3 * f < m)
    (hq : (1 + 3 * f * (m - 3 * f)).Prime)
    {A B0 : ℕ} (hA : Orthog.mass B 0 0 = A)
    (hB0 : (letI := Orthog.dualFintype W; ∑ ξ : Module.Dual (ZMod 3) W,
            if ξ u = 0 then Nat.card (Orthog.radical B ξ) else 0) = B0) :
    HasCount ((3 * m - 8 * f) * A + 8 * f * B0) := by
  obtain ⟨H, hG, hfin, ρ, hsurj, hodd, hs, hf10⟩ := prime_aux_exists m f hm hf hlt hq
  exact hasCount_of_aux_extra B u hu ha ρ hsurj hodd hs hf10 hA hB0

private def act3 {Y : Type} [AddCommGroup Y] (T : Y →+ Y) (k : ZMod 3) (y : Y) : Y :=
  match k.val with
  | 0 => y
  | 1 => T y
  | _ => T (T y)

private theorem act3_zero_k {Y : Type} [AddCommGroup Y] (T : Y →+ Y) (y : Y) :
    act3 T 0 y = y := rfl

private theorem act3_one_k {Y : Type} [AddCommGroup Y] (T : Y →+ Y) (y : Y) :
    act3 T 1 y = T y := rfl

private theorem act3_zero_y {Y : Type} [AddCommGroup Y] (T : Y →+ Y) (k : ZMod 3) :
    act3 T k 0 = 0 := by
  unfold act3
  match k.val with
  | 0 => rfl
  | 1 => exact map_zero T
  | _ + 2 => simp only [map_zero]

private theorem act3_add_y {Y : Type} [AddCommGroup Y] (T : Y →+ Y) (k : ZMod 3) (x y : Y) :
    act3 T k (x + y) = act3 T k x + act3 T k y := by
  unfold act3
  match k.val with
  | 0 => rfl
  | 1 => exact map_add T x y
  | _ + 2 => simp only [map_add]

private theorem act3_add_k {Y : Type} [AddCommGroup Y] (T : Y →+ Y)
    (hT3 : ∀ y, T (T (T y)) = y) (j k : ZMod 3) (y : Y) :
    act3 T (j + k) y = act3 T j (act3 T k y) := by
  fin_cases j <;> fin_cases k <;>
    (first | rfl | exact (hT3 y).symm | exact (hT3 (T y)).symm)

private structure Semi3 {Y : Type} [AddCommGroup Y] (T : Y →+ Y)
    (hT3 : ∀ y, T (T (T y)) = y) where
  y : Y
  a : ZMod 3

private theorem Semi3.ext {Y : Type} [AddCommGroup Y] {T : Y →+ Y}
    {hT3 : ∀ y, T (T (T y)) = y} {x z : Semi3 T hT3}
    (hy : x.y = z.y) (ha : x.a = z.a) : x = z := by
  cases x
  cases z
  simp only [Semi3.mk.injEq]
  exact ⟨hy, ha⟩

private instance {Y : Type} [AddCommGroup Y] (T : Y →+ Y)
    (hT3 : ∀ y, T (T (T y)) = y) : Group (Semi3 T hT3) where
  mul x z := ⟨x.y + act3 T x.a z.y, x.a + z.a⟩
  one := ⟨0, 0⟩
  inv x := ⟨-(act3 T (-x.a) x.y), -x.a⟩
  mul_assoc x z w := by
    apply Semi3.ext
    · change x.y + act3 T x.a z.y + act3 T (x.a + z.a) w.y =
        x.y + act3 T x.a (z.y + act3 T z.a w.y)
      rw [act3_add_k T hT3, act3_add_y, add_assoc]
    · exact add_assoc _ _ _
  one_mul x := by
    apply Semi3.ext
    · change 0 + act3 T 0 x.y = x.y
      rw [act3_zero_k, zero_add]
    · exact zero_add _
  mul_one x := by
    apply Semi3.ext
    · change x.y + act3 T x.a 0 = x.y
      rw [act3_zero_y, add_zero]
    · exact add_zero _
  inv_mul_cancel x := by
    apply Semi3.ext
    · change -(act3 T (-x.a) x.y) + act3 T (-x.a) x.y = 0
      exact neg_add_cancel _
    · exact neg_add_cancel _

private theorem norm_aux_exists (U V0 : ℕ) (hs1 : 1 < U * U + 3 * V0 * V0)
    (hcop : Nat.Coprime (U * U + 3 * V0 * V0) 6) :
    ∃ (H : Type) (_ : Group H) (_ : Finite H) (ρ : H →* Multiplicative (ZMod 3)),
      Function.Surjective ρ ∧
      Odd (Nat.card H) ∧
      Nat.card (ConjClasses ρ.ker) = U * U + 3 * V0 * V0 ∧
      Nat.card (Paired.fiber (fun x => (ρ x).toAdd) 1 0) = Nat.card ρ.ker * 1 := by
  let s := U * U + 3 * V0 * V0
  let g := Nat.gcd U V0
  have hg_pos : 0 < g := by
    by_cases hU : U = 0
    · have hV : 0 < V0 := by
        by_contra h0
        have hV0 : V0 = 0 := by omega
        rw [hU, hV0] at hs1
        omega
      exact Nat.gcd_pos_of_pos_right U hV
    · exact Nat.gcd_pos_of_pos_left V0 (Nat.pos_of_ne_zero hU)
  let u' := U / g
  let v' := V0 / g
  let M := u' * u' + 3 * v' * v'
  have hgu : g * u' = U := Nat.mul_div_cancel' (Nat.gcd_dvd_left U V0)
  have hgv : g * v' = V0 := Nat.mul_div_cancel' (Nat.gcd_dvd_right U V0)
  have hMs : M * (g * g) = s := by
    calc M * (g * g)
        = (g * u') * (g * u') + 3 * (g * v') * (g * v') := by dsimp [M]; ring
      _ = U * U + 3 * V0 * V0 := by rw [hgu, hgv]
  have hM_pos : 0 < M := by
    by_contra h0
    have hM0 : M = 0 := by omega
    rw [hM0, zero_mul] at hMs
    have : 1 < s := hs1
    omega
  let : NeZero M := ⟨hM_pos.ne'⟩
  let : NeZero g := ⟨hg_pos.ne'⟩
  have hcop_M6 : Nat.Coprime M 6 := hcop.coprime_dvd_left ⟨g * g, hMs.symm⟩
  have hcop_g6 : Nat.Coprime g 6 := hcop.coprime_dvd_left ⟨M * g, by
    change s = g * (M * g)
    rw [← hMs]
    ring⟩
  have hcop_M2 : Nat.Coprime M 2 := hcop_M6.coprime_dvd_right (by decide : 2 ∣ 6)
  have hcop_M3 : Nat.Coprime M 3 := hcop_M6.coprime_dvd_right (by decide : 3 ∣ 6)
  have hcop_g3 : Nat.Coprime g 3 := hcop_g6.coprime_dvd_right (by decide : 3 ∣ 6)
  have hodd_s : Odd s := by
    have hcop_s2 : Nat.Coprime s 2 := hcop.coprime_dvd_right (by decide : 2 ∣ 6)
    rw [Nat.odd_iff]
    have h2 := Nat.gcd_rec 2 s
    have hgcd : Nat.gcd 2 s = 1 := hcop_s2.symm
    rw [hgcd] at h2
    have hlt2 : s % 2 < 2 := Nat.mod_lt s (by decide)
    by_contra hne
    have hz : s % 2 = 0 := by omega
    rw [hz] at h2
    norm_num at h2
  have hcop_uv : Nat.Coprime u' v' := Nat.coprime_div_gcd_div_gcd hg_pos
  have hcop_vM : Nat.Coprime v' M := by
    have h1 : Nat.Coprime v' (u' * u') := hcop_uv.symm.mul_right hcop_uv.symm
    refine Nat.coprime_of_dvd fun p hp hdv hdM => ?_
    have hdv3 : p ∣ 3 * v' * v' := dvd_mul_of_dvd_right hdv (3 * v')
    have hdu2 : p ∣ u' * u' := (Nat.dvd_add_left hdv3).mp hdM
    exact hp.not_dvd_one (h1 ▸ Nat.dvd_gcd hdv hdu2)
  have hcop_2vM : Nat.Coprime (2 * v') M := hcop_M2.symm.mul_left hcop_vM
  obtain ⟨c2v, hc2v⟩ := (ZMod.isUnit_iff_coprime (2 * v') M).mpr hcop_2vM
  let inv2v : ZMod M := (c2v⁻¹ : (ZMod M)ˣ).val
  have h2v : (2 * (v' : ZMod M)) * inv2v = 1 := by
    have hcast : ((2 * v' : ℕ) : ZMod M) = 2 * (v' : ZMod M) := by push_cast; rfl
    rw [← hcast, ← hc2v]
    exact Units.mul_inv c2v
  let rM : ZMod M := ((u' : ZMod M) - (v' : ZMod M)) * inv2v
  have hM0 : (u' : ZMod M) * (u' : ZMod M) + 3 * (v' : ZMod M) * (v' : ZMod M) = 0 := by
    have hself : ((u' * u' + 3 * v' * v' : ℕ) : ZMod M) = 0 := ZMod.natCast_self M
    push_cast at hself
    exact hself
  have hrM : rM * rM + rM + 1 = 0 := by
    have h1 : (2 * (v' : ZMod M)) * rM = (u' : ZMod M) - (v' : ZMod M) := by
      dsimp [rM]
      calc (2 * (v' : ZMod M)) * (((u' : ZMod M) - (v' : ZMod M)) * inv2v)
          = ((u' : ZMod M) - (v' : ZMod M)) * ((2 * (v' : ZMod M)) * inv2v) := by ring
        _ = (u' : ZMod M) - (v' : ZMod M) := by rw [h2v, mul_one]
    have h2 : (2 * (v' : ZMod M)) ^ 2 * (rM * rM + rM + 1) = 0 := by
      calc (2 * (v' : ZMod M)) ^ 2 * (rM * rM + rM + 1)
          = ((2 * (v' : ZMod M)) * rM) ^ 2 +
              (2 * (v' : ZMod M)) * ((2 * (v' : ZMod M)) * rM) +
              (2 * (v' : ZMod M)) ^ 2 := by ring
        _ = ((u' : ZMod M) - (v' : ZMod M)) ^ 2 +
              (2 * (v' : ZMod M)) * ((u' : ZMod M) - (v' : ZMod M)) +
              (2 * (v' : ZMod M)) ^ 2 := by rw [h1]
        _ = (u' : ZMod M) * (u' : ZMod M) + 3 * (v' : ZMod M) * (v' : ZMod M) := by ring
        _ = 0 := hM0
    calc rM * rM + rM + 1
        = ((2 * (v' : ZMod M)) * inv2v) ^ 2 * (rM * rM + rM + 1) := by
            rw [h2v, one_pow, one_mul]
      _ = inv2v ^ 2 * ((2 * (v' : ZMod M)) ^ 2 * (rM * rM + rM + 1)) := by ring
      _ = 0 := by rw [h2, mul_zero]
  let Y := ZMod M × ZMod g × ZMod g
  let T : Y →+ Y :=
    { toFun := fun p => (rM * p.1, -p.2.2, p.2.1 - p.2.2)
      map_zero' := by
        apply Prod.ext
        · exact mul_zero rM
        · apply Prod.ext
          · exact neg_zero
          · exact sub_zero 0
      map_add' := fun p q => by
        apply Prod.ext
        · exact mul_add rM p.1 q.1
        · apply Prod.ext
          · exact neg_add p.2.2 q.2.2
          · change (p.2.1 + q.2.1) - (p.2.2 + q.2.2) = (p.2.1 - p.2.2) + (q.2.1 - q.2.2)
            ring }
  have hT2 (y : Y) : T (T y) + T y + y = 0 := by
    apply Prod.ext
    · change rM * (rM * y.1) + rM * y.1 + y.1 = 0
      calc rM * (rM * y.1) + rM * y.1 + y.1
          = (rM * rM + rM + 1) * y.1 := by ring
        _ = 0 := by rw [hrM, zero_mul]
    · apply Prod.ext
      · change -(y.2.1 - y.2.2) + (-y.2.2) + y.2.1 = 0
        ring
      · change (-y.2.2 - (y.2.1 - y.2.2)) + (y.2.1 - y.2.2) + y.2.2 = 0
        ring
  have hT3 (y : Y) : T (T (T y)) = y := by
    have h1 := hT2 y
    have h2 := hT2 (T y)
    have hsum : T (T (T y)) + (T (T y) + T y) = y + (T (T y) + T y) := by
      rw [← add_assoc, h2, add_comm y, h1]
    exact add_right_cancel hsum
  have h3M : IsUnit (3 : ZMod M) := (ZMod.isUnit_iff_coprime 3 M).mpr hcop_M3.symm
  have h3g : IsUnit (3 : ZMod g) := (ZMod.isUnit_iff_coprime 3 g).mpr hcop_g3.symm
  have hfix (y : Y) (hy : T y = y) : y = 0 := by
    have h3y : y + y + y = 0 := by
      have h1 := hT2 y
      rw [hy, hy] at h1
      exact h1
    apply Prod.ext
    · have hx : (3 : ZMod M) * y.1 = 0 := by
        have := congrArg Prod.fst h3y
        change y.1 + y.1 + y.1 = 0 at this
        calc (3 : ZMod M) * y.1 = y.1 + y.1 + y.1 := by ring
          _ = 0 := this
      exact h3M.mul_right_eq_zero.mp hx
    · apply Prod.ext
      · have ha : (3 : ZMod g) * y.2.1 = 0 := by
          have := congrArg (fun p : Y => p.2.1) h3y
          change y.2.1 + y.2.1 + y.2.1 = 0 at this
          calc (3 : ZMod g) * y.2.1 = y.2.1 + y.2.1 + y.2.1 := by ring
            _ = 0 := this
        exact h3g.mul_right_eq_zero.mp ha
      · have hb : (3 : ZMod g) * y.2.2 = 0 := by
          have := congrArg (fun p : Y => p.2.2) h3y
          change y.2.2 + y.2.2 + y.2.2 = 0 at this
          calc (3 : ZMod g) * y.2.2 = y.2.2 + y.2.2 + y.2.2 := by ring
            _ = 0 := this
        exact h3g.mul_right_eq_zero.mp hb
  let coordsS : Semi3 T hT3 ≃ Y × ZMod 3 :=
    { toFun := fun x => (x.y, x.a)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hfinS : Finite (Semi3 T hT3) := Finite.of_equiv (Y × ZMod 3) coordsS.symm
  have hY_card : Nat.card Y = s := by
    change Nat.card (ZMod M × ZMod g × ZMod g) = s
    rw [Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      ZMod.card, ZMod.card, hMs]
  have hoddS : Odd (Nat.card (Semi3 T hT3)) := by
    rw [Nat.card_congr coordsS, Nat.card_prod, hY_card, Nat.card_eq_fintype_card, ZMod.card]
    exact hodd_s.mul (by decide : Odd 3)
  let ρ : Semi3 T hT3 →* Multiplicative (ZMod 3) :=
    { toFun := fun x => Multiplicative.ofAdd x.a
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hsurj : Function.Surjective ρ := fun c => ⟨⟨0, c.toAdd⟩, rfl⟩
  let kerEquiv : ρ.ker ≃* Multiplicative Y :=
    { toFun := fun x => Multiplicative.ofAdd x.val.y
      invFun := fun y => ⟨⟨y.toAdd, 0⟩, rfl⟩
      left_inv := fun x => by
        apply Subtype.ext
        exact Semi3.ext rfl (by exact x.property.symm)
      right_inv := fun _ => rfl
      map_mul' := fun x z => by
        change Multiplicative.ofAdd (x.val.y + act3 T x.val.a z.val.y) =
          Multiplicative.ofAdd (x.val.y + z.val.y)
        have hxa : x.val.a = 0 := x.property
        rw [hxa, act3_zero_k] }
  have hker_card : Nat.card ρ.ker = s := by
    rw [Nat.card_congr kerEquiv.toEquiv]
    exact hY_card
  have hker_conj : Nat.card (ConjClasses ρ.ker) = s := by
    rw [Nat.card_congr (conjClassesEquiv kerEquiv)]
    let eConj : Multiplicative Y ≃ ConjClasses (Multiplicative Y) :=
      Equiv.ofBijective ConjClasses.mk
        ⟨fun a b hab => isConj_iff_eq.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hab),
          ConjClasses.mk_surjective⟩
    rw [← Nat.card_congr eConj]
    exact hY_card
  let fibEquiv : Paired.fiber (fun x : Semi3 T hT3 => (ρ x).toAdd) 1 0 ≃ Y :=
    { toFun := fun p => p.val.1.y
      invFun := fun y =>
        ⟨(⟨y, 1⟩, ⟨0, 0⟩),
          by
            apply Semi3.ext
            · change y + act3 T 1 0 = 0 + act3 T 0 y
              rw [act3_zero_y, act3_zero_k, add_zero, zero_add]
            · change (1 : ZMod 3) + 0 = 0 + 1
              ring,
          rfl, rfl⟩
      left_inv := fun p => by
        apply Subtype.ext
        have ha1 : p.val.1.a = 1 := p.property.2.1
        have ha2 : p.val.2.a = 0 := p.property.2.2
        have hy := congrArg Semi3.y p.property.1
        change p.val.1.y + act3 T p.val.1.a p.val.2.y =
          p.val.2.y + act3 T p.val.2.a p.val.1.y at hy
        rw [ha1, ha2, act3_one_k, act3_zero_k, add_comm p.val.2.y p.val.1.y] at hy
        have hzy : p.val.2.y = 0 := hfix p.val.2.y (add_left_cancel hy)
        apply Prod.ext
        · exact Semi3.ext rfl ha1.symm
        · exact Semi3.ext hzy.symm ha2.symm
      right_inv := fun _ => rfl }
  have hfib10 : Nat.card (Paired.fiber (fun x : Semi3 T hT3 => (ρ x).toAdd) 1 0) =
      Nat.card ρ.ker * 1 := by
    rw [Nat.card_congr fibEquiv, hY_card, hker_card, mul_one]
  exact ⟨Semi3 T hT3, inferInstance, hfinS, ρ, hsurj, hoddS, hker_conj, hfib10⟩

theorem hasCount_norm_aux {V W : Type} [AddCommGroup V] [Module (ZMod 3) V]
    [AddCommGroup W] [Module (ZMod 3) W] [Finite V] [Finite W]
    (B : V →ₗ[ZMod 3] V →ₗ[ZMod 3] W) (h : V →ₗ[ZMod 3] W)
    (ha : ∀ v, B v v = 0) (hne : B ≠ 0 ∨ h ≠ 0)
    (U V0 : ℕ) (hs1 : 1 < U * U + 3 * V0 * V0)
    (hcop : Nat.Coprime (U * U + 3 * V0 * V0) 6)
    {A F : ℕ} (hA : Orthog.mass B h 0 = A) (hF : Orthog.mass B h 1 = F)
    {t : ℕ} (ht : 3 * t = (U * U + 3 * V0 * V0) * A + 8 * F) :
    HasCount t := by
  obtain ⟨H, hG, hfin, ρ, hsurj, hodd, hs, hf10⟩ := norm_aux_exists U V0 hs1 hcop
  refine hasCount_of_aux B h ha hne ρ hsurj hodd hs hf10 ?_
  rw [hA, hF, mul_one]
  exact ht

theorem hasCount_norm_aux_extra {V W : Type} [AddCommGroup V] [Module (ZMod 3) V]
    [AddCommGroup W] [Module (ZMod 3) W] [Finite V] [Finite W]
    (B : V →ₗ[ZMod 3] V →ₗ[ZMod 3] W) (u : W) (hu : u ≠ 0)
    (ha : ∀ v, B v v = 0)
    (U V0 : ℕ) (hs1 : 1 < U * U + 3 * V0 * V0)
    (hcop : Nat.Coprime (U * U + 3 * V0 * V0) 6)
    {A B0 : ℕ} (hA : Orthog.mass B 0 0 = A)
    (hB0 : (letI := Orthog.dualFintype W; ∑ ξ : Module.Dual (ZMod 3) W,
            if ξ u = 0 then Nat.card (Orthog.radical B ξ) else 0) = B0) :
    HasCount ((U * U + 3 * V0 * V0) * A + 8 * B0) := by
  obtain ⟨H, hG, hfin, ρ, hsurj, hodd, hs, hf10⟩ := norm_aux_exists U V0 hs1 hcop
  simpa only [mul_one] using
    hasCount_of_aux_extra B u hu ha ρ hsurj hodd hs hf10 hA hB0

theorem prime_of_dvd_all {q B G : ℕ} (hq1 : 1 < q) (hsq : q < (B + 1) * (B + 1))
    (hdvd : ∀ p : ℕ, p.Prime → p ≤ B → p ∣ G) (hgcd : Nat.gcd q (G % q) = 1) :
    q.Prime := by
  have hgcdG : Nat.gcd q G = 1 := by
    rw [Nat.gcd_rec, Nat.gcd_comm]
    exact hgcd
  by_contra hn
  have hp := Nat.minFac_prime hq1.ne'
  have hmsq := Nat.minFac_sq_le_self (by omega) hn
  rw [sq] at hmsq
  have hle : q.minFac ≤ B := by
    by_contra! hgt
    have h1 : B + 1 ≤ q.minFac := hgt
    exact hsq.not_ge ((Nat.mul_le_mul h1 h1).trans hmsq)
  have hd := Nat.dvd_gcd (Nat.minFac_dvd q) (hdvd q.minFac hp hle)
  rw [hgcdG] at hd
  exact hp.not_dvd_one hd

theorem prime_of_gcd_ge_two {q B G : ℕ} (hq1 : 1 < q) (hsq : q < (B + 1) * (B + 1))
    (hdiv : ∀ n : ℕ, 2 ≤ n → n ≤ B → 2 ≤ Nat.gcd n (G % n))
    (hgcd : Nat.gcd q (G % q) = 1) :
    q.Prime := by
  refine prime_of_dvd_all hq1 hsq (fun p hp hle => ?_) hgcd
  have h2 := hdiv p hp.two_le hle
  have hge : 2 ≤ Nat.gcd p G := by
    rwa [Nat.gcd_rec, Nat.gcd_comm]
  rcases (Nat.dvd_prime hp).mp (Nat.gcd_dvd_left p G) with h1 | heq
  · omega
  · rw [← heq]
    exact Nat.gcd_dvd_right p G

theorem prime_of_factorial_gcd {q B : ℕ} (hq1 : 1 < q) (hsq : q < (B + 1) * (B + 1))
    (hgcd : Nat.gcd q (Nat.factorial B % q) = 1) :
    q.Prime :=
  prime_of_dvd_all hq1 hsq (fun _ hp hle => Nat.dvd_factorial hp.pos hle) hgcd

theorem prime_of_wheel_product {q B : ℕ} (hq1 : 1 < q) (hsq : q < (B + 1) * (B + 1))
    (hgcd : Nat.gcd q (wheel B % q) = 1) :
    q.Prime :=
  prime_of_dvd_all hq1 hsq
    (fun _ hp hle => (wheel_eq_primorial B) ▸ hp.dvd_primorial_iff.mpr hle) hgcd

theorem rect_cover {c f w H v : ℕ} (hc : 0 < c) (hf : 0 < f) (hcop : Nat.Coprime c f)
    (hw : f ≤ w) (hH : c ≤ H)
    (hlo : (c - 1) * (f - 1) ≤ v)
    (hhi : v + (c - 1) * (f - 1) ≤ c * (w - 1) + f * (H - 1)) :
    ∃ i j : ℕ, i < w ∧ j < H ∧ c * i + f * j = v := by
  let : NeZero f := ⟨hf.ne'⟩
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime c f).mpr hcop
  let i0 : ℕ := ((u⁻¹ : (ZMod f)ˣ).val * (v : ZMod f)).val
  have hi0_lt : i0 < f := ZMod.val_lt _
  have hmod : c * i0 ≡ v [MOD f] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    change (c : ZMod f) * (((u⁻¹ : (ZMod f)ˣ).val * (v : ZMod f)).val : ZMod f) = (v : ZMod f)
    rw [ZMod.natCast_zmod_val, ← hu, ← mul_assoc]
    have hmul : (u : ZMod f) * (u⁻¹ : (ZMod f)ˣ).val = 1 := Units.mul_inv u
    rw [hmul, one_mul]
  have hci0_le : c * i0 ≤ v := by
    by_contra! hgt
    have hci0_bound : c * i0 < v + f := by
      have hi0_le : i0 ≤ f - 1 := by omega
      have h1 : c * i0 ≤ c * (f - 1) := Nat.mul_le_mul_left c hi0_le
      have h2 : c * (f - 1) = (c - 1) * (f - 1) + (f - 1) := by
        cases c with
        | zero => omega
        | succ c' => simp only [Nat.add_sub_cancel, Nat.succ_mul]
      omega
    have hdvd : f ∣ c * i0 - v := (Nat.modEq_iff_dvd' hgt.le).mp hmod.symm
    have hfle : f ≤ c * i0 - v := Nat.le_of_dvd (by omega) hdvd
    omega
  have hdvd0 : f ∣ v - c * i0 := (Nat.modEq_iff_dvd' hci0_le).mp hmod
  let j0 : ℕ := (v - c * i0) / f
  have heq0 : c * i0 + f * j0 = v := by
    have := Nat.mul_div_cancel' hdvd0
    dsimp [j0]
    omega
  by_cases hj0 : j0 < H
  · exact ⟨i0, j0, lt_of_lt_of_le hi0_lt hw, hj0, heq0⟩
  · let q : ℕ := (j0 - H) / c + 1
    have hcq_gt : j0 - H < c * q := by
      dsimp [q]
      have hdm := Nat.div_add_mod (j0 - H) c
      have hml := Nat.mod_lt (j0 - H) hc
      rw [mul_add, mul_one]
      omega
    have hcq_le : c * q ≤ j0 - H + c := by
      dsimp [q]
      have hdm := Nat.div_add_mod (j0 - H) c
      rw [mul_add, mul_one]
      omega
    have hcq_le_j0 : c * q ≤ j0 := by omega
    let i := i0 + f * q
    let j := j0 - c * q
    have hj_lt : j < H := by dsimp [j]; omega
    have hj_ge : H - c ≤ j := by dsimp [j]; omega
    have heq : c * i + f * j = v := by
      have hsub : f * (j0 - c * q) + f * (c * q) = f * j0 := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hcq_le_j0]
      have htot : c * i + f * j + f * (c * q) = v + f * (c * q) := by
        calc c * i + f * j + f * (c * q)
            = c * i0 + (f * (j0 - c * q) + f * (c * q)) + c * (f * q) := by dsimp [i, j]; ring
          _ = c * i0 + f * j0 + c * (f * q) := by rw [hsub]
          _ = v + f * (c * q) := by rw [heq0]; ring
      exact Nat.add_right_cancel htot
    have hi_lt : i < w := by
      by_contra! hwle
      have hci : c * w ≤ c * i := Nat.mul_le_mul_left c hwle
      have hfj : f * (H - c) ≤ f * j := Nat.mul_le_mul_left f hj_ge
      have hbound : c * w + f * (H - c) + (c - 1) * (f - 1) =
          c * (w - 1) + f * (H - 1) + 1 := by
        zify [hc, hf, hH, show 1 ≤ w by omega, show 1 ≤ H by omega]
        ring
      omega
    exact ⟨i, j, hi_lt, hj_lt, heq⟩

theorem rect_cover_closed {r s I J v : ℕ} (hr : 0 < r) (hs : 0 < s) (hcop : Nat.Coprime r s)
    (hI : s ≤ I) (hJ : r ≤ J)
    (hlo : r * s ≤ v) (hhi : v + r * s ≤ r * I + s * J) :
    ∃ i j : ℕ, i ≤ I ∧ j ≤ J ∧ r * i + s * j = v := by
  have hsub : (r - 1) * (s - 1) ≤ r * s := Nat.mul_le_mul (Nat.sub_le r 1) (Nat.sub_le s 1)
  obtain ⟨i, j, hi, hj, heq⟩ :=
    rect_cover (w := I + 1) (H := J + 1) hr hs hcop (by omega) (by omega)
      (hsub.trans hlo) (by simp only [Nat.add_sub_cancel]; omega)
  exact ⟨i, j, by omega, by omega, heq⟩

end OddSpectrum
