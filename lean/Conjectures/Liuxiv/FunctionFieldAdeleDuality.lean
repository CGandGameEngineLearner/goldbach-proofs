import Conjectures.Liuxiv.FunctionFieldAdeleObstruction

/-!
# Rational frequencies on a function field's additive adelic quotient

Liu, 2612.0205v2, Lemma 8.1 (ii), pp. 77–78. Fix a nontrivial
locally constant additive character trivial on the principal adeles.
Every locally constant character on a finite power of the quotient is
obtained from a unique tuple of rational scalars. A bilinear pairing
surjective onto the dual therefore supplies all frequencies.

The arithmetic step is a count. Two independently scaled characters
at pole bound E descend together to the obstruction at D − E, with D
a common kernel box. Riemann's inequality gives more pairs of sections
than characters of this finite group as E grows along a single place.
A collision produces a nonzero linear relation over the function field.
-/

noncomputable section
namespace Liuxiv.FunctionFieldAdeleDuality

open FunctionFieldAdeleCocompact FunctionFieldAdeleObstruction FunctionFieldIdeleDegree
open FunctionFieldRiemannRochBounds FunctionFieldRiemannInequality PrincipalAdeleDiscreteness
open FunctionFieldIdeleDivisor
open scoped Topology

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]
variable (h : IsGlobalFunctionField k F)


variable (D E : GlobalFunctionFieldPlace k F →₀ ℤ)

theorem mul_box {x y : FunctionFieldAdeleRing k F} (hx : x ∈ box h D) (hy : y ∈ box h E) :
    x * y ∈ box h (D + E) := by
  intro w
  change (lift h (D + E)).val w * (x w * y w) ∈ w.localIntegers
  rw [lift_add]
  change ((lift h D).val w * (lift h E).val w) * (x w * y w) ∈ w.localIntegers
  rw [mul_mul_mul_comm]
  exact w.localIntegers.mul_mem (hx w) (hy w)

variable (χ φ : AddChar (FunctionFieldAdeleRing k F) ℂ)

def orbit : F →+ AddChar (FunctionFieldAdeleRing k F) ℂ where
  toFun a := χ.compAddMonoidHom (AddMonoidHom.mulLeft (diagonalEmbedding h a))
  map_zero' := by
    apply AddChar.ext
    intro x
    change χ (diagonalEmbedding h 0 * x) = 1
    rw [map_zero, zero_mul, AddChar.map_zero_eq_one]
  map_add' a b := by
    apply AddChar.ext
    intro x
    change χ (diagonalEmbedding h (a + b) * x) =
      χ (diagonalEmbedding h a * x) * χ (diagonalEmbedding h b * x)
    rw [map_add, add_mul, AddChar.map_add_eq_mul]

theorem orbit_apply (a : F) (x : FunctionFieldAdeleRing k F) :
    orbit h χ a x = χ (diagonalEmbedding h a * x) := rfl

theorem orbit_mul (a b : F) : orbit h (orbit h χ a) b = orbit h χ (a * b) := by
  apply AddChar.ext
  intro x
  rw [orbit_apply, orbit_apply, orbit_apply, map_mul (diagonalEmbedding h), mul_assoc]

theorem orbit_one : orbit h χ 1 = χ := by
  apply AddChar.ext
  intro x
  rw [orbit_apply, map_one, one_mul]

theorem orbit_injective (hn : χ ≠ 0) : Function.Injective (orbit h χ) := by
  intro a b he
  by_contra hab
  have he' : orbit h χ (a - b) = 0 := by rw [map_sub, he, sub_self]
  have ha := congrArg (fun ψ => orbit h ψ (a - b)⁻¹) he'
  change orbit h (orbit h χ (a - b)) _ = orbit h 0 _ at ha
  rw [orbit_mul, mul_inv_cancel₀ (sub_ne_zero.mpr hab), orbit_one] at ha
  apply hn
  rw [ha]
  exact AddChar.ext _ _ (fun _ => rfl)

def principalTrivial : Prop := ∀ a : F, χ (diagonalEmbedding h a) = 1

theorem orbit_principal (hp : principalTrivial h χ) (a : F) :
    principalTrivial h (orbit h χ a) := by
  intro b
  rw [orbit_apply, ← map_mul]
  exact hp (a * b)

theorem orbit_box (hs : ∀ x ∈ box h D, χ x = 1)
    (a : space h E) (x : FunctionFieldAdeleRing k F) (hx : x ∈ box h (D - E)) :
    orbit h χ a.val x = 1 := by
  apply hs
  have hmul := mul_box h E (D - E) ((diagonal_mem_box h E _).mpr a.property) hx
  rwa [add_sub_cancel] at hmul

section Descent

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (p : A →+ B) (hs : Function.Surjective p)
    (ψ : AddChar A ℂ) (ht : ∀ x, p x = 0 → ψ x = 1)

include hs ht in
theorem descends : ∃ f : AddChar B ℂ, ∀ x, f (p x) = ψ x := by
  let f := QuotientAddGroup.lift p.ker ψ.toAddMonoidHom (by
    intro x hx
    exact ht x hx)
  let e := QuotientAddGroup.quotientKerEquivOfSurjective p hs
  refine ⟨AddChar.toAddMonoidHomEquiv.symm (f.comp e.symm.toAddMonoidHom), fun x => ?_⟩
  change (f (e.symm (e (QuotientAddGroup.mk x)))).toMul = _
  rw [e.symm_apply_apply]
  rfl

variable {I : Type*}

include hs in
theorem collide [Finite B] (m : I → AddChar A ℂ)
    (htm : ∀ i x, p x = 0 → m i x = 1)
    (hsize : Nat.card B < Nat.card I) :
    ∃ i j, m i = m j ∧ i ≠ j := by
  classical
  let := Fintype.ofFinite B
  choose f hf using (fun i => descends p hs (m i) (htm i))
  have hcard : Nat.card (AddChar B ℂ) = Nat.card B := by
    rw [Nat.card_eq_fintype_card, AddChar.card_eq, Nat.card_eq_fintype_card]
  have hn : ¬Function.Injective f := fun hfi => by
    have h := Nat.card_le_card_of_injective f hfi
    omega
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨i, j, hij, hne⟩ := hn
  refine ⟨i, j, AddChar.ext _ _ fun x => ?_, hne⟩
  rw [← hf, hij, hf]

end Descent

theorem chart_bound (C : ℕ) (v : GlobalFunctionFieldPlace k F) :
    ∃ n : ℕ, Nat.card k ^ (C + n * v.degree) <
      Nat.card (space h (Finsupp.single v (n : ℤ)) × space h (Finsupp.single v (n : ℤ))) := by
  have : Finite k := h.1
  let := Fintype.ofFinite k
  let n := C + 2 * (riemannConstant h).toNat + 1
  let B := Finsupp.single v (n : ℤ)
  have := space_finiteDimensional h B
  refine ⟨n, ?_⟩
  rw [Nat.card_prod, Module.natCard_eq_pow_finrank (K := k) (V := space h B), ← pow_add]
  apply Nat.pow_lt_pow_right (by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card)
  change C + n * v.degree < ell h B + ell h B
  have ht := riemann_inequality h B
  have hv := Nat.le_mul_of_pos_right n (degree_pos v h)
  unfold B at ht ⊢
  rw [weighted_single, mul_comm (v.degree : ℤ), ← Nat.cast_mul] at ht
  omega

theorem orbit_vanish (hp : principalTrivial h χ)
    (hs : ∀ x ∈ box h D, χ x = 1) (a : space h E)
    (x : FunctionFieldAdeleRing k F) (hx : ∃ y, x - diagonalEmbedding h y ∈ box h (D - E)) :
    orbit h χ a.val x = 1 := by
  obtain ⟨y, hy⟩ := hx
  have ht := orbit_box h D E χ hs a _ hy
  rwa [AddChar.map_sub_eq_div, orbit_principal h χ hp a.val y, div_one] at ht

theorem card_bound (v : GlobalFunctionFieldPlace k F) (n : ℕ) :
    Nat.card (Obstruction h (D - Finsupp.single v (n : ℤ))) ≤
      Nat.card k ^ ((riemannConstant h - defect h D).toNat + n * v.degree) := by
  have : Finite k := h.1
  rw [card_obstruction]
  apply Nat.pow_le_pow_right Nat.card_pos
  have hm := ell_mono h (D - Finsupp.single v (n : ℤ)) D
    (sub_le_self _ (Finsupp.single_nonneg.mpr (Int.natCast_nonneg _)))
  unfold defect
  rw [map_sub, weighted_single, mul_comm (v.degree : ℤ), ← Nat.cast_mul]
  omega

/-- Simultaneous descent forces a nontrivial rational relation. -/
theorem character_relation (hp : principalTrivial h χ) (hp' : principalTrivial h φ)
    (hs : ∀ x ∈ box h D, χ x = 1) (hs' : ∀ x ∈ box h D, φ x = 1) :
    ∃ a b : F, orbit h φ a = orbit h χ b ∧ (a ≠ 0 ∨ b ≠ 0) := by
  obtain ⟨v⟩ := nonempty_place h
  obtain ⟨n, hn⟩ := chart_bound h (riemannConstant h - defect h D).toNat v
  let B := Finsupp.single v (n : ℤ)
  have hlt : Nat.card (Obstruction h (D - B)) < Nat.card (space h B × space h B) :=
    lt_of_le_of_lt (card_bound h D v n) hn
  let m := fun i : space h B × space h B => orbit h φ i.1.val + orbit h χ i.2.val
  have ht (i) (x) (hx : obstruction h (D - B) x = 0) : m i x = 1 := by
    have he := (obstruction_eq_zero h (D - B) x).mp hx
    unfold m
    rw [AddChar.add_apply, orbit_vanish h D B φ hp' hs' i.1 x he,
        orbit_vanish h D B χ hp hs i.2 x he, one_mul]
  have := finite_obstruction h (D - B)
  obtain ⟨i, j, hij, hne⟩ := collide _ (obstruction_surjective h (D - B)) m ht hlt
  refine ⟨i.1.val - j.1.val, j.2.val - i.2.val, ?_, ?_⟩
  · rw [map_sub, map_sub, sub_eq_sub_iff_add_eq_add, add_comm (orbit h χ j.2.val)]
    exact hij
  · by_contra! he
    exact hne (Prod.ext (Subtype.ext (sub_eq_zero.mp he.1))
      (Subtype.ext (sub_eq_zero.mp he.2).symm))

theorem exists_unique_orbit (hn : χ ≠ 0) (hp : principalTrivial h χ) (hp' : principalTrivial h φ)
    (hc : IsLocallyConstant χ) (hc' : IsLocallyConstant φ) :
    ∃! a : F, orbit h χ a = φ := by
  have hx := (hc.isOpen_fiber 1).mem_nhds (show χ 0 = 1 from χ.map_zero_eq_one)
  have hy := (hc'.isOpen_fiber 1).mem_nhds (show φ 0 = 1 from φ.map_zero_eq_one)
  obtain ⟨B, _, hB⟩ := (box_nhds_iff h _).mp (Filter.inter_mem hx hy)
  obtain ⟨a, b, he, hor⟩ := character_relation h B χ φ hp hp'
    (fun _ ht => (hB ht).1) (fun _ ht => (hB ht).2)
  have ha : a ≠ 0 := by
    intro ha
    apply hor.resolve_left (not_not.mpr ha)
    apply orbit_injective h χ hn
    rw [← he, ha, map_zero, map_zero]
  have hdiv : orbit h χ (b / a) = φ := by
    rw [div_eq_mul_inv, ← orbit_mul, ← he, orbit_mul, mul_inv_cancel₀ ha, orbit_one]
  exact ⟨b / a, hdiv, fun c hce => orbit_injective h χ hn (hce.trans hdiv.symm)⟩

/-- A sufficiently small box has a nonzero finite obstruction. -/
theorem exists_character :
    ∃ ψ : AddChar (FunctionFieldAdeleRing k F) ℂ,
      ψ ≠ 0 ∧ principalTrivial h ψ ∧ IsLocallyConstant ψ := by
  have : Finite k := h.1
  let := Fintype.ofFinite k
  obtain ⟨v⟩ := nonempty_place h
  let B := Finsupp.single v (-2 : ℤ)
  have hcard : 1 < Nat.card (Obstruction h B) := by
    rw [card_obstruction]
    have hq : 1 < Nat.card k := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
    apply one_lt_pow₀ hq
    have hv := degree_pos v h
    have hg := constant_nonneg h
    unfold defect B
    rw [weighted_single]
    omega
  have := finite_obstruction h B
  let := Fintype.ofFinite (Obstruction h B)
  have : Nontrivial (Obstruction h B) := Fintype.one_lt_card_iff_nontrivial.mp
    (by rwa [Nat.card_eq_fintype_card] at hcard)
  obtain ⟨b, hb⟩ := exists_ne (0 : Obstruction h B)
  obtain ⟨η, hη⟩ := AddChar.exists_apply_ne_zero.mpr hb
  refine ⟨η.compAddMonoidHom (obstruction h B), ?_, ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := obstruction_surjective h B b
    intro he
    exact hη (congrArg (fun ψ : AddChar (FunctionFieldAdeleRing k F) ℂ => ψ x) he)
  · intro a
    rw [AddChar.compAddMonoidHom_apply, obstruction_principal, AddChar.map_zero_eq_one]
  · rw [IsLocallyConstant.iff_exists_open]
    intro x
    refine ⟨{z | z - x ∈ box h B}, (isOpen_box h B).preimage
      (continuous_id.sub continuous_const), ?_, ?_⟩
    · change x - x ∈ box h B
      rw [sub_self]
      exact (all_boxes_iff h 0).mpr rfl B
    intro y hy
    have he := obstruction_box h B (show y - x ∈ box h B from hy)
    rw [map_sub, sub_eq_zero] at he
    exact congrArg η he

abbrev Classes (h : IsGlobalFunctionField k F) :=
  FunctionFieldAdeleRing k F ⧸ principalAdeles h

def frequency (hp : principalTrivial h χ) (a : F) : AddChar (Classes h) ℂ :=
  AddChar.toAddMonoidHomEquiv.symm (QuotientAddGroup.lift (principalAdeles h)
    (orbit h χ a).toAddMonoidHom (by
      rintro _ ⟨b, rfl⟩
      exact orbit_principal h χ hp a b))

theorem frequency_mk (hp : principalTrivial h χ) (a : F) (x : FunctionFieldAdeleRing k F) :
    frequency h χ hp a (QuotientAddGroup.mk x) = χ (diagonalEmbedding h a * x) := rfl

theorem frequency_injective (hn : χ ≠ 0) (hp : principalTrivial h χ) :
    Function.Injective (frequency h χ hp) := by
  intro a b he
  apply orbit_injective h χ hn
  apply AddChar.ext
  intro x
  exact congrArg (fun ψ : AddChar (Classes h) ℂ => ψ (QuotientAddGroup.mk x)) he

theorem frequency_exhaustive (hn : χ ≠ 0) (hp : principalTrivial h χ) (hc : IsLocallyConstant χ)
    (ψ : AddChar (Classes h) ℂ) (hl : IsLocallyConstant ψ) :
    ∃! a : F, frequency h χ hp a = ψ := by
  let φ := ψ.compAddMonoidHom (QuotientAddGroup.mk' (principalAdeles h))
  have hp' : principalTrivial h φ := by
    intro a
    change ψ (QuotientAddGroup.mk (diagonalEmbedding h a)) = 1
    have hz : QuotientAddGroup.mk (s := principalAdeles h) (diagonalEmbedding h a) = 0 := by
      rw [QuotientAddGroup.eq_zero_iff]
      exact ⟨a, rfl⟩
    rw [hz, AddChar.map_zero_eq_one]
  have hc' : IsLocallyConstant φ := hl.comp_continuous QuotientAddGroup.continuous_mk
  obtain ⟨a, ha, _⟩ := exists_unique_orbit h χ φ hn hp hp' hc hc'
  have he : frequency h χ hp a = ψ := by
    apply AddChar.ext
    intro x
    induction x using QuotientAddGroup.induction_on with
    | H x => exact congrArg (fun τ : AddChar (FunctionFieldAdeleRing k F) ℂ => τ x) ha
  exact ⟨a, he, fun b hb => frequency_injective h χ hn hp (hb.trans he.symm)⟩

theorem frequency_locallyConstant (hp : principalTrivial h χ) (hc : IsLocallyConstant χ)
    (a : F) : IsLocallyConstant (frequency h χ hp a) := by
  intro U
  rw [← (QuotientAddGroup.isQuotientMap_mk (principalAdeles h)).isOpen_preimage]
  exact hc.comp_continuous (continuous_const.mul continuous_id) U

section Coordinates

variable {ι : Type*} [Fintype ι]

def vectorFrequency (hp : principalTrivial h χ) (a : ι → F) :
    AddChar (ι → Classes h) ℂ :=
  ∑ i, (frequency h χ hp (a i)).compAddMonoidHom (Pi.evalAddMonoidHom _ i)

theorem vectorFrequency_apply (hp : principalTrivial h χ) (a : ι → F) (x : ι → Classes h) :
    vectorFrequency h χ hp a x = ∏ i, frequency h χ hp (a i) (x i) :=
  AddChar.sum_apply _ _ _

theorem vectorFrequency_mk (hp : principalTrivial h χ) (a : ι → F)
    (x : ι → FunctionFieldAdeleRing k F) :
    vectorFrequency h χ hp a (fun i => QuotientAddGroup.mk (x i)) =
      χ (∑ i, diagonalEmbedding h (a i) * x i) := by
  rw [vectorFrequency_apply]
  change ∏ i, χ (diagonalEmbedding h (a i) * x i) = _
  exact (congrArg Additive.toMul (map_sum χ.toAddMonoidHom
      (fun i => diagonalEmbedding h (a i) * x i) Finset.univ)).symm

theorem vectorFrequency_single [DecidableEq ι] (hp : principalTrivial h χ) (a : ι → F)
    (i : ι) (x : Classes h) :
    vectorFrequency h χ hp a (Pi.single i x) = frequency h χ hp (a i) x := by
  rw [vectorFrequency_apply, Finset.prod_eq_single i, Pi.single_eq_same]
  · intro j _ hji
    rw [Pi.single_eq_of_ne hji, AddChar.map_zero_eq_one]
  · exact fun hi => False.elim (hi (Finset.mem_univ i))

theorem vectorFrequency_injective (hn : χ ≠ 0) (hp : principalTrivial h χ) :
    Function.Injective (vectorFrequency (ι := ι) h χ hp) := by
  classical
  intro a b he
  funext i
  apply frequency_injective h χ hn hp
  apply AddChar.ext
  intro x
  rw [← vectorFrequency_single h χ hp a i, he, vectorFrequency_single]

theorem vectorFrequency_exhaustive (hn : χ ≠ 0) (hp : principalTrivial h χ)
    (hc : IsLocallyConstant χ) (ψ : AddChar (ι → Classes h) ℂ) (hl : IsLocallyConstant ψ) :
    ∃! a : ι → F, vectorFrequency h χ hp a = ψ := by
  classical
  let e (i : ι) : Classes h →+ (ι → Classes h) := AddMonoidHom.mk' (Pi.single (M := fun _ : ι => Classes h) i)
    (by intro x y; rw [Pi.single_add])
  have ha (i) : ∃ b, frequency h χ hp b = ψ.compAddMonoidHom (e i) :=
    (frequency_exhaustive h χ hn hp hc _ (hl.comp_continuous (continuous_single i))).exists
  choose a hdata using ha
  have he : vectorFrequency h χ hp a = ψ := by
    apply AddChar.ext
    intro x
    rw [vectorFrequency_apply]
    simp_rw [hdata]
    have ht := map_sum ψ.toAddMonoidHom (fun i => Pi.single i (x i)) Finset.univ
    rw [Finset.univ_sum_single] at ht
    exact (congrArg Additive.toMul ht).symm
  exact ⟨a, he, fun b hb => vectorFrequency_injective h χ hn hp (hb.trans he.symm)⟩


theorem vectorFrequency_locallyConstant (hp : principalTrivial h χ)
    (hc : IsLocallyConstant χ) (a : ι → F) : IsLocallyConstant (vectorFrequency h χ hp a) := by
  have he : ⇑(vectorFrequency h χ hp a) = fun x => ∏ i, frequency h χ hp (a i) (x i) :=
    funext (vectorFrequency_apply h χ hp a)
  rw [he]
  suffices hprod : ∀ s : Finset ι, IsLocallyConstant
      (fun x : ι → Classes h => ∏ i ∈ s, frequency h χ hp (a i) (x i)) from hprod _
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact IsLocallyConstant.const (1 : ℂ)
  | @insert i s his ih =>
    simp_rw [Finset.prod_insert his]
    exact ((frequency_locallyConstant h χ hp hc (a i)).comp_continuous
      (continuous_apply i)).mul ih

variable {X : Type*} [AddCommGroup X] [Module F X] [DecidableEq ι]
    (b : X →ₗ[F] (ι → F) →ₗ[F] F)

def pairingFrequency (hp : principalTrivial h χ) (a : X) : AddChar (ι → Classes h) ℂ :=
  vectorFrequency h χ hp (fun i => b a (Pi.single i 1))

theorem pairingFrequency_mk (hp : principalTrivial h χ) (a : X)
    (x : ι → FunctionFieldAdeleRing k F) :
    pairingFrequency h χ b hp a (fun i => QuotientAddGroup.mk (x i)) =
      χ (∑ i, diagonalEmbedding h (b a (Pi.single i 1)) * x i) :=
  vectorFrequency_mk h χ hp _ x

/-- Lemma 8.1(ii) supplies all locally constant frequencies on the additive quotient. -/
theorem pairing_exhaustive (hn : χ ≠ 0) (hp : principalTrivial h χ)
    (hc : IsLocallyConstant χ) (hb : Function.Surjective b)
    (ψ : AddChar (ι → Classes h) ℂ) (hl : IsLocallyConstant ψ) :
    ∃ a : X, pairingFrequency h χ b hp a = ψ := by
  obtain ⟨u, hu, _⟩ := vectorFrequency_exhaustive h χ hn hp hc ψ hl
  let l : (ι → F) →ₗ[F] F := ∑ i, u i • LinearMap.proj i
  obtain ⟨a, ha⟩ := hb l
  have he : (fun i => b a (Pi.single i 1)) = u := by
    funext i
    rw [ha]
    simp [l, LinearMap.sum_apply, Pi.single_apply]
  exact ⟨a, by rw [pairingFrequency, he, hu]⟩

end Coordinates

end Liuxiv.FunctionFieldAdeleDuality
end
