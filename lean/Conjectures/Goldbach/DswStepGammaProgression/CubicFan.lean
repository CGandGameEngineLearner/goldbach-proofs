import Conjectures.Goldbach.DswStepGammaProgression.CubicPath

/- Cubic interaction for characteristic two. Adapted from TgfqtShort/ToricWeight by @lovelytoady, 354e3d8172. -/
noncomputable section
namespace GammaProg.RH

section
open Finset
open scoped Classical BigOperators
open GammaDwork Filter Module HilbertStep
open scoped Topology

namespace Toric

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {k L : Type} [Field k] [Field L] [Algebra k L]


theorem acl_decideTri [Fintype I] {u : I → L} (hu : AlgebraicIndependent k u) (B : Finset I)
    (x : I → L) (h : ∀ A : IntermediateField k L,
      (∀ i ∈ B, x i ∈ A) → (∀ i ∉ B, u i ∈ A) →
      (∀ z : L, z^3 ∈ A → z ∈ A) → ∀ i ∈ B, u i ∈ A) :
    AlgebraicIndependent k (fun i : ↥B => x i.val) := by
  let v (i) := if i ∈ B then x i else u i
  have hx (i) (hi : i ∈ B) : x i ∈ acl k v := by simpa [v,hi] using acl_self (k:=k) v i
  have hy (i) (hi : i ∉ B) : u i ∈ acl k v := by simpa [v,hi] using acl_self (k:=k) v i
  have hall := h (acl k v) hx hy (fun _ => acl_power (by decide))
  have hw : AlgebraicIndependent k v :=
    acl_exchange hu fun i => if hi : i ∈ B then hall i hi else hy i hi
  have he : v ∘ (Subtype.val : ↥B → I) = fun i : ↥B => x i.val :=
    funext fun i => ite_eq_left i.property
  rw [← he]
  exact hw.comp _ Subtype.val_injective

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S T L : Type} [Field L] [Fintype I] [Fintype S] [Fintype T]
variable {F : Fan I S} {u v : T → S} {b c : S → L}

def gradientTri (F : Fan I S) (u v : T → S) (b c X Y : S → L) (Z : T → L)
    (f : (I → ℤ) →+ ℤ) :=
  (∑ i, ((f (F.ray i) : L) * (3 * X i)) * c i) +
  ((∑ i, ((f (F.ray i) : L) * b i) * Y i) +
   ∑ t, (f (F.comboTri u v t) : L) * Z t)


structure BadTri (F : Fan I S) (u v : T → S) (b c : S → L) where
  X : S → L
  Y : S → L
  Z : T → L
  xGood : agrees F X
  yGood : agrees F Y
  nz : ∃ i, X i ≠ 0
  cross : ∀ t, Z t ^ 3 = X (u t) ^ 2 * X (v t)
  mixed : ∀ i j, Y i ^ 3 * X j = Y j ^ 3 * X i
  base : (∑ i, b i * Y i) = 0
  vanishes : ∀ f, gradientTri F u v b c X Y Z f = 0


namespace BadTri
variable (D : BadTri F u v b c)

def dilate (a : L) (ha : a ≠ 0) : BadTri F u v b c where
  X i := D.X i * a
  Y i := D.Y i * a
  Z t := D.Z t * a
  xGood := agrees_smul D.xGood _
  yGood := agrees_smul D.yGood _
  nz := by obtain ⟨i,h⟩ := D.nz;exact ⟨i,mul_ne_zero h ha⟩
  cross t := by rw [mul_pow,D.cross];ring
  mixed i j := by rw [mul_pow,mul_pow];linear_combination a^4 * D.mixed i j
  base := by simp only [← mul_assoc,← sum_mul,D.base,zero_mul]
  vanishes f := by
    have he := congrArg (· * a) (D.vanishes f)
    simp only [gradientTri,add_mul,sum_mul,zero_mul,mul_assoc,mul_comm a] at he ⊢
    exact he
end BadTri

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S T L : Type} [Field L] [Fintype I] [Fintype S] [Fintype T]
variable {F : Fan I S} {u v : T → S} {b c : S → L}
variable {k : Type} [Field k] [Algebra k L] {β : S → k}
namespace BadTri
variable (D : BadTri F u v (algebraMap k L ∘ β) c)

theorem solve (h2 : (3:L) ≠ 0) {P : Mask F.cone} (E : IntegralFace F P)
    (hn : ∀ i ∈ E.box, D.X i ≠ 0) (A : IntermediateField k L)
    (hx : ∀ i, D.X i ∈ A) (hy : ∀ i, D.Y i ∈ A) (hs : ∀ z : L, z^3 ∈ A → z ∈ A)
    (hc : ∀ i ∉ E.box, c i ∈ A) (i : S) (hi : i ∈ E.box) : c i ∈ A := by
  have hz (t) : D.Z t ∈ A := hs _ (by rw [D.cross]; exact A.mul_mem (A.toSubalgebra.pow_mem (hx _) 2) (hx _))
  let f := E.dual i
  let g (j : S) := ((f (F.ray j) : L) * (3 * D.X j)) * c j
  have he : ∑ j ∈ E.box, g j = 3 * D.X i * c i := by
    rw [sum_eq_single_of_mem i hi]
    · unfold g f
      rw [E.unit i hi i hi,ite_eq_left rfl,Int.cast_one,one_mul]
    intro j hj hji
    unfold g f
    rw [E.unit i hi j hj,ite_eq_right (Ne.symm hji),Int.cast_zero,zero_mul,zero_mul]
  have hu := D.vanishes f
  rw [gradientTri,← sum_add_sum_compl E.box g,he,add_assoc] at hu
  have h₂ : (3:L) ∈ A := by simp
  refine mem_solve (A.mul_mem h₂ (hx i)) (mul_ne_zero h2 (hn i hi)) ?_ hu
  refine A.add_mem (A.sum_mem fun j hj => ?_) (A.add_mem (A.sum_mem fun j _ => ?_)
    (A.sum_mem fun t _ => ?_))
  · exact A.mul_mem (A.mul_mem (intCast_mem _ _) (A.mul_mem h₂ (hx j))) (hc j (mem_compl.mp hj))
  · exact A.mul_mem (A.mul_mem (intCast_mem _ _) (A.algebraMap_mem _)) (hy j)
  · exact A.mul_mem (intCast_mem _ _) (hz t)

theorem both {i j : S} (hi : D.X i ≠ 0) (hj : D.Y j ≠ 0) :
    D.Y i ≠ 0 ∧ D.X j ≠ 0 := by
  have he : D.Y i ^ 3 * D.X j ≠ 0 := by
    rw [D.mixed]
    exact mul_ne_zero (pow_ne_zero 3 hj) hi
  exact ⟨fun h => he (by rw [h,zero_pow (by decide : 3 ≠ 0),zero_mul]),
    (mul_ne_zero_iff.mp he).2⟩
end BadTri

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S T L : Type} [Field L] [Fintype I] [Fintype S] [Fintype T]
variable {F : Fan I S} {u v : T → S} {b c : S → L}
variable {k : Type} [Field k] [Algebra k L] {β : S → k}
namespace BadTri
variable (D : BadTri F u v (algebraMap k L ∘ β) c)

variable {P : Mask F.cone} (E : IntegralFace F P)
variable (hX : ∀ i, P.onFace (F.point i) ↔ D.X i ≠ 0)
variable (h2 : (3:L) ≠ 0) (hc : AlgebraicIndependent k c)

include hX h2 hc in
theorem dead (hy : ∀ i, D.Y i = 0) (a : S) (ha : a ∈ E.box) (hx : D.X a = 1) :
    False := by
  obtain ⟨χ,hχ⟩ := D.xGood
  have hp (j) : P.onFace (F.point j) ↔ χ (F.point j) ≠ 0 := by rw [hχ];exact hX j
  have hn (i) (hi : i ∈ E.box) := (hX i).mp (E.supported i hi)
  have hi : AlgebraicIndependent k (fun i : ↥E.box => D.X i.val) := by
    refine acl_decideTri hc E.box D.X (fun A H H' H'' => D.solve h2 E hn A ?_ ?_ H'' H')
    · intro i
      rw [← hχ]
      exact E.in_field χ hp A (fun j hj => by rw [hχ]; exact H j hj) i
    · intro i
      rw [hy]
      exact A.zero_mem
  exact independent_not_one hi ⟨a,ha⟩ hx

include hX h2 hc in
theorem alive (hi : Function.Injective F.ray) (hb : ∀ i, β i ≠ 0)
    (j : S) (hj : D.Y j ≠ 0) (a : S) (ha : a ∈ E.box) (hx : D.X a = 1) : False := by
  obtain ⟨χ,hχ⟩ := D.yGood
  have hp (i) : P.onFace (F.point i) ↔ χ (F.point i) ≠ 0 := by
    rw [hχ,hX]
    exact ⟨fun he => (D.both he hj).1,fun he => (D.both (one_ne_zero ∘ (hx.symm.trans ·)) he).2⟩
  have hn (i) (hi : i ∈ E.box) := (hX i).mp (E.supported i hi)
  have h₁ := (D.both (hn a ha) hj).1
  have ht : AlgebraicIndependent k (fun i : ↥E.box => χ (F.point i.val)) := by
    refine acl_decideTri hc E.box (fun i => χ (F.point i)) (fun A H H' H'' => ?_)
    have hm (i) : D.Y i ∈ A := by rw [← hχ]; exact E.in_field χ hp A H i
    refine D.solve h2 E hn A (fun i => ?_) hm H'' H'
    have hmul := D.mixed i a
    rw [hx,mul_one] at hmul
    rw [show D.X i = (D.Y i)^3 / (D.Y a)^3 from
      (eq_div_iff (pow_ne_zero _ h₁)).mpr ((mul_comm _ _).trans hmul.symm)]
    exact A.div_mem (A.toSubalgebra.pow_mem (hm _) 3) (A.toSubalgebra.pow_mem (hm _) 3)
  apply E.independent_no_zero χ hp hi β hb ⟨a,E.supported a ha⟩ ht
  simp only [hχ]
  exact D.base
end BadTri

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S T L : Type} [Field L] [Fintype I] [Fintype S] [Fintype T]
variable {F : Fan I S} {u v : T → S} {b c : S → L}
variable {k : Type} [Field k] [Algebra k L] {β : S → k}
namespace BadTri
variable (D : BadTri F u v (algebraMap k L ∘ β) c)

include D in
theorem impossible (h2 : (3:L) ≠ 0) (hc : AlgebraicIndependent k c)
    (hF : F.unimod) (hi : Function.Injective F.ray) (hb : ∀ i, β i ≠ 0) : False := by
  obtain ⟨χ,hχ⟩ := D.xGood
  let P := live χ
  have hp (i) : P.onFace (F.point i) ↔ D.X i ≠ 0 := by
    change χ _ ≠ 0 ↔ _
    rw [hχ]
  obtain ⟨E⟩ := hF P
  obtain ⟨j,hj⟩ := D.nz
  obtain ⟨a,ha⟩ := E.has_index ((hp j).mpr hj)
  have hz := (hp a).mp (E.supported a ha)
  let G := D.dilate (D.X a)⁻¹ (inv_ne_zero hz)
  have hX (i) : P.onFace (F.point i) ↔ G.X i ≠ 0 := by
    change _ ↔ D.X i * (D.X a)⁻¹ ≠ 0
    rw [hp,mul_ne_zero_iff,and_iff_left (inv_ne_zero hz)]
  have hx : G.X a = 1 := mul_inv_cancel₀ hz
  by_cases hy : ∀ i, G.Y i = 0
  · exact G.dead E hX h2 hc hy a ha hx
  · obtain ⟨e,he⟩ := not_forall.mp hy
    exact G.alive E hX h2 hc hi hb e he a ha hx
end BadTri

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S T : Type} [Fintype I] [Nonempty S]
namespace Fan
variable (F : Fan I S) (u v : T → S)

def addSquareTri (u : T → S) : S ⊕ T → S := Sum.elim id u

abbrev quadraticTri := F.raiseTri (addSquareTri u) (addSquareTri v)

def lowRayTri := F.raiseInsTri (addSquareTri u) (addSquareTri v)

def sqMapTri (x : F.cone) : Option I → ℤ := attach (x.val + x.val + x.val) (F.height x.val)

def sqMapQTri : (I → ℚ) →ₗ[ℚ] Option I → ℚ where
  toFun x := attach (x+x+x) (F.realDeg x)
  map_add' x y := by
    simp only [attach,map_add,add_smul];abel
  map_smul' a x := by
    simp only [RingHom.id_apply,attach,map_smul,smul_eq_mul,smul_add,map_add,mul_smul]

omit [Nonempty S] in
theorem sqMap_castTri (x : F.cone) :
    castQ _ (F.sqMapTri x) = F.sqMapQTri (castQ _ x.val) := by
  change castQ _ (F.sqMapTri x) = attach _ _
  rw [F.real_height]
  funext j
  rw [coord_cast,sqMapTri]
  cases j with
  | none => rw [(attach_at _ _).1,(attach_at _ _).1]
  | some j => rw [(attach_at _ _).2,(attach_at _ _).2];simp [coord_cast]

theorem sqMap_memTri (x : F.cone) : F.sqMapTri x ∈ (F.quadraticTri u v).cone := by
  intro f hf
  rw [sqMap_castTri]
  apply x.property (f.comp F.sqMapQTri)
  intro e
  have h := hf (Sum.inr (Sum.inl e))
  rw [LinearMap.comp_apply]
  change 0 ≤ f (F.sqMapQTri (castQ _ (F.point e).val))
  rw [← sqMap_castTri,sqMapTri,show F.height (F.point e).val = 1 from F.height_ray e]
  exact h

def diagonalTri : F.cone →+ (F.quadraticTri u v).cone where
  toFun x := ⟨F.sqMapTri x,F.sqMap_memTri u v x⟩
  map_zero' := by apply Subtype.ext;change F.sqMapTri 0 = 0;simp [sqMapTri,attach]
  map_add' x y := by
    apply Subtype.ext
    change F.sqMapTri (x+y) = F.sqMapTri x + F.sqMapTri y
    simp only [sqMapTri,attach,AddSubmonoid.coe_add,map_add,add_smul];abel

theorem diagonal_ptTri (i : S) :
    F.diagonalTri u v (F.point i) = (F.quadraticTri u v).point (.inr (.inl i)) := by
  apply Subtype.ext
  change F.sqMapTri (F.point i) = _
  rw [sqMapTri,show F.height (F.point i).val = 1 from F.height_ray i]
  rfl

end Fan

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S T : Type} [Fintype I] [Nonempty S]
namespace Fan
variable (F : Fan I S) (u v : T → S)
variable {L : Type} [Field L] (χ : AddChar (F.quadraticTri u v).cone L)

def valXTri (i : S) := χ ((F.quadraticTri u v).point (.inr (.inl i)))
def valYTri (i : S) := χ ((F.quadraticTri u v).point (.inl i))
def valZTri (t : T) := χ ((F.quadraticTri u v).point (.inr (.inr t)))

theorem valX_goodTri : agrees F (F.valXTri u v χ) :=
  ⟨χ.compAddMonoidHom (F.diagonalTri u v),fun i => congrArg χ (F.diagonal_ptTri u v i)⟩

theorem valY_goodTri : agrees F (F.valYTri u v χ) :=
  ⟨χ.compAddMonoidHom (F.lowRayTri u v),fun _ => rfl⟩

theorem val_crossTri (t : T) : F.valZTri u v χ t ^ 3 =
    F.valXTri u v χ (u t) ^ 2 * F.valXTri u v χ (v t) := by
  simp only [valZTri,valXTri,pow_succ,pow_zero,one_mul,← AddChar.map_add_eq_mul]
  apply congrArg χ
  apply Subtype.ext
  let x := F.ray (u t)
  let y := F.ray (v t)
  change attach (x+x+y) 1 + attach (x+x+y) 1 + attach (x+x+y) 1 = attach (x+x+x) 1 + attach (x+x+x) 1 + attach (y+y+y) 1
  simp only [attach,map_add,one_smul]
  abel

theorem val_mixedTri (i j : S) : F.valYTri u v χ i ^ 3 * F.valXTri u v χ j =
    F.valYTri u v χ j ^ 3 * F.valXTri u v χ i := by
  simp only [valYTri,valXTri,pow_succ,pow_zero,one_mul,← AddChar.map_add_eq_mul]
  apply congrArg χ
  apply Subtype.ext
  let x := F.ray i
  let y := F.ray j
  change pad I ℤ x + pad I ℤ x + pad I ℤ x + attach (y+y+y) 1 = pad I ℤ y + pad I ℤ y + pad I ℤ y + attach (x+x+x) 1
  simp only [attach,map_add,one_smul]
  abel

end Fan

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S T : Type} [Fintype I] [Nonempty S]
namespace Fan
variable (F : Fan I S) (u v : T → S)
variable {L : Type} [Field L] (χ : AddChar (F.quadraticTri u v).cone L)
variable [Fintype S] [Fintype T] (b c : S → L)

def qCoeffTri (T : Type) (b c : S → L) : S ⊕ S ⊕ T → L :=
  Sum.elim b (Sum.elim c (fun _ => 1))

theorem q_gradTri (h : stationary (F.quadraticTri u v) (qCoeffTri T b c) χ)
    (f : (I → ℤ) →+ ℤ) :
    gradientTri F u v b c (F.valXTri u v χ) (F.valYTri u v χ) (F.valZTri u v χ) f = 0 := by
  have e := stationary_along h (f.comp (strip I ℤ).toAddMonoidHom)
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type] at e
  have hh (x : I → ℤ) : strip I ℤ (attach x 1) = x := funext (attach_at x 1).2
  simp only [AddMonoidHom.comp_apply,LinearMap.toAddMonoidHom_coe,quadraticTri,raiseTri,enlargedTri,
    Sum.elim_inl,Sum.elim_inr,Function.comp_apply,strip_pad,hh] at e
  change (∑ i, ((f (F.ray i):L) * b i) * F.valYTri u v χ i) +
    ((∑ i, ((f (F.ray i + F.ray i + F.ray i):L) * c i) * F.valXTri u v χ i) +
    ∑ t, ((f (F.comboTri u v t):L) * 1) * F.valZTri u v χ t) = 0 at e
  rw [gradientTri,add_left_comm]
  refine Eq.trans ?_ e
  simp only [map_add,Int.cast_add,mul_one]
  congr 2
  exact sum_congr rfl fun i _ => by ring

def testLowTri : (Option I → ℤ) →+ ℤ :=
  F.height.comp (strip I ℤ).toAddMonoidHom - 3 • (LinearMap.proj (R:=ℤ) none).toAddMonoidHom

omit [Nonempty S] [Fintype S] [Fintype T] in
theorem test_lowTri (e : S) : F.testLowTri (pad I ℤ (F.ray e)) = 1 := by
  change F.height (F.ray e) - 3 • (0:ℤ) = 1
  simp [F.height_ray]

omit [Nonempty S] [Fintype S] [Fintype T] in
theorem test_highTri (e j : S) : F.testLowTri (attach (F.ray e + F.ray e + F.ray j) 1) = 0 := by
  change F.height (strip I ℤ (attach (F.ray e + F.ray e + F.ray j) 1)) -
    (3:ℕ) • (attach (F.ray e + F.ray e + F.ray j) 1 none) = 0
  rw [(attach_at _ _).1]
  have hh (x : I → ℤ) : strip I ℤ (attach x 1) = x := funext (attach_at x 1).2
  rw [hh,map_add,map_add,F.height_ray,F.height_ray]
  norm_num

theorem q_baseTri (h : stationary (F.quadraticTri u v) (qCoeffTri T b c) χ) :
    (∑ i, b i * F.valYTri u v χ i) = 0 := by
  have e := stationary_along h F.testLowTri
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type] at e
  simp only [quadraticTri,raiseTri,enlargedTri,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,
    qCoeffTri,comboTri,test_highTri,test_lowTri,Int.cast_one,Int.cast_zero,one_mul,zero_mul,
    sum_const_zero,add_zero] at e
  exact e

end Fan

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S T : Type} [Fintype I] [Nonempty S]
namespace Fan
variable (F : Fan I S) (u v : T → S)
variable {L : Type} [Field L] (χ : AddChar (F.quadraticTri u v).cone L)
variable [Fintype S] [Fintype T] (b c : S → L)

theorem base_forcesTri (h : stationary (F.quadraticTri u v) (qCoeffTri T b c) χ)
    (hn : F.ND b) (hx : ∀ i, F.valXTri u v χ i = 0) (e : S ⊕ S ⊕ T) :
    χ ((F.quadraticTri u v).point e) = 0 := by
  have hz (t) : F.valZTri u v χ t = 0 := by
    have he := F.val_crossTri u v χ t
    rw [hx,zero_pow (by decide : 2 ≠ 0),zero_mul] at he
    exact eq_zero_of_pow_eq_zero he
  have hy (i) : F.valYTri u v χ i = 0 := by
    obtain ⟨φ,hφ⟩ := F.valY_goodTri u v χ
    rw [← hφ]
    refine hn φ φ.map_zero_eq_one φ.map_add_eq_mul ?_ i
    intro j
    have he := F.q_gradTri u v χ b c h (LinearMap.proj (R:=ℤ) j).toAddMonoidHom
    simp only [gradientTri,hx,hz,mul_zero,zero_mul,sum_const_zero,zero_add,add_zero] at he
    simp only [hφ]
    exact he
  rcases e with i|i|t
  · exact hy i
  · exact hx i
  · exact hz t

theorem obstructTri (hn : F.ND b) (h : ¬ (F.quadraticTri u v).ND (qCoeffTri T b c)) :
    Nonempty (BadTri F u v b c) := by
  unfold ND at h
  push Not at h
  obtain ⟨x,h0,hm,hg,e,he⟩ := h
  let φ : AddChar (F.quadraticTri u v).cone L := ⟨x,h0,hm⟩
  have hh : stationary (F.quadraticTri u v) (qCoeffTri T b c) φ := hg
  refine ⟨⟨F.valXTri u v φ,F.valYTri u v φ,F.valZTri u v φ,F.valX_goodTri u v φ,F.valY_goodTri u v φ,
    ?_,F.val_crossTri u v φ,F.val_mixedTri u v φ,F.q_baseTri u v φ b c hh,F.q_gradTri u v φ b c hh⟩⟩
  by_contra! h'
  exact he (F.base_forcesTri u v φ b c hh hn h' e)
end Fan

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S T L : Type} [Field L] [Fintype I] [Fintype S] [Fintype T]
variable {F : Fan I S} {u v : T → S} {b c : S → L}

namespace BadTri
variable (U : Ultrafilter M) {g : M → S → L} (D : ∀ m, BadTri F u v b (g m))

def ultraBad : BadTri F u v (fun i => collect U (fun _ => b i))
    (fun i => collect U (fun m => g m i)) where
  X i := collect U (fun m => (D m).X i)
  Y i := collect U (fun m => (D m).Y i)
  Z t := collect U (fun m => (D m).Z t)
  xGood := collect_agrees U (x:=fun m => (D m).X) (fun m => (D m).xGood)
  yGood := collect_agrees U (x:=fun m => (D m).Y) (fun m => (D m).yGood)
  nz := collect_nz U (f:=fun m => (D m).X) (fun m => (D m).nz)
  cross t := by
    rw [← map_pow,← map_pow,← map_mul,collect_eq]
    exact Eventually.of_forall (fun m => (D m).cross t)
  mixed i j := by
    rw [← map_pow,← map_pow,← map_mul,← map_mul,collect_eq]
    exact Eventually.of_forall (fun m => (D m).mixed i j)
  base := by
    simp only [← map_mul,collect_sum,collect_zero]
    exact Eventually.of_forall (fun m => (D m).base)
  vanishes f := by
    have h2 : (3:ultra U L) = collect U (fun _ => (3:L)) := by
      simpa using collect_integer (K:=L) U 3
    simp only [gradientTri,h2,collect_integer U,← map_mul,collect_sum,← map_add,collect_zero]
    exact Eventually.of_forall (fun m => (D m).vanishes f)
end BadTri

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S T k L : Type} [Fintype I] [Fintype S] [Fintype T] [Nonempty S]
variable [Field k] [Field L] [Infinite k] (i : k →+* L)
namespace Fan
variable (F : Fan I S) (u v : T → S) (β : S → k)

theorem good_squareTri (h2 : (3:k) ≠ 0) (hF : F.unimod) (hi : Function.Injective F.ray)
    (hb : ∀ e, β e ≠ 0) (hn : F.ND (i ∘ β)) :
    ∃ c : S → k, (F.quadraticTri u v).ND (qCoeffTri T (i ∘ β) (i ∘ c)) := by
  by_contra! h
  let U := testFilter S k
  let _ : Algebra k (ultra U L) := (constantMap U i).toAlgebra
  obtain ⟨x,hx⟩ := generic_coord S i rfl
  have H (m : Tests S k) : Nonempty (BadTri F u v (i ∘ β) (i ∘ x m)) :=
    F.obstructTri u v _ _ hn (h _)
  let D := fun m => Classical.choice (H m)
  have ht : (3:ultra U L) ≠ 0 := by
    simpa only [map_ofNat] using ((map_ne_zero (algebraMap k (ultra U L))).mpr h2)
  exact BadTri.impossible (β:=β) (k:=k) (BadTri.ultraBad U D) ht hx hF hi hb


end Fan

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S : Type} [Fintype I] {F : Fan I S}


theorem three_bar (hp : p = 2) : (3:Bar p) ≠ 0 := by
  simpa only [Nat.cast_ofNat] using mt (CharP.cast_eq_zero_iff (Bar p) p 3).mp
    (show ¬p ∣ 3 by rw [hp]; decide)

namespace Fan
variable [Fintype S] [Nonempty S] (b : S → Bar p)


theorem unimod_pathTri (a : I → S) (ho : p=2) (hF : F.unimod)
    (hi : Function.Injective F.ray) (hb : ∀ e, b e ≠ 0) (hn : F.ND (residue (ink b))) :
    F.goodPathTri a b := by
  intro k
  let A := Fin (k+1)
  let u (e : Fin k × I) := (e.1.castSucc,a e.2)
  let v (e : Fin k × I) := (e.1.succ,a e.2)
  have hs : (F.spread A).ND (padicResidueLift p ∘ replicate A b) := by
    rw [← res_map]
    exact F.spread_residue b hn
  obtain ⟨c,hc⟩ := (F.spread A).good_squareTri (padicResidueLift p) u v (replicate A b)
    (three_bar ho) (unimod_spread hF A) (F.spread_inj A hi) (fun e => hb e.2) hs
  refine ⟨c,?_⟩
  have he : padicResidueLift p ∘ paint k I b c =
      qCoeffTri (Fin k × I) (padicResidueLift p ∘ replicate A b) (padicResidueLift p ∘ c) := by
    funext e
    rcases e with i | i | t
    · rfl
    · rfl
    · exact map_one _
  rw [res_map,he]
  exact hc
end Fan

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S : Type} [Fintype I] [Fintype S] [Nonempty S]
variable {F : Fan I S} {a : I → S} {d k : ℕ} (b : S → Bar p)
namespace Spin
open Fan PhasePath

variable (R : Spin F) (ι : ℂ_[p] ≃+* ℂ) {B : Type} [Fintype B]
    (N : Model (F.D (ink b)) B)

theorem bound_two (hd : 1 ≤ d) {s : ℕ} (hs : 1 ≤ s) (h : R.valid b (p^(d*s)))
    (ho : p=2) (hu : F.unimod) (hi : Function.Injective F.ray)
    (hb : ∀ e, b e ≠ 0) (hn : F.ND (residue (ink b))) (ha : F.marking (p:=p) a) :
    ‖ι (R.phaseSum b hd hs h)‖ ≤
      F.bound * Real.sqrt ((p^(d*s):ℕ):ℝ) ^ Fintype.card I :=
  R.weightTri b ι ho hd hs h hn ha (unimod_pathTri b a ho hu hi hb hn)

theorem bound_all (hd : 1 ≤ d) {s : ℕ} (hs : 1 ≤ s) (h : R.valid b (p^(d*s)))
    (hu : F.unimod) (hi : Function.Injective F.ray)
    (hb : ∀ e, b e ≠ 0) (hn : F.ND (residue (ink b))) (ha : F.marking (p:=p) a) :
    ‖ι (R.phaseSum b hd hs h)‖ ≤
      F.bound * Real.sqrt ((p^(d*s):ℕ):ℝ) ^ Fintype.card I := by
  rcases (Fact.out : p.Prime).eq_two_or_odd with h2|ho
  · exact R.bound_two b ι hd hs h h2 hu hi hb hn ha
  · exact R.bound b ι hd hs h (Nat.odd_iff.mpr ho) hu hi hb hn ha

end Spin

end

end Toric

end

end GammaProg.RH
