import Conjectures.Langlands.GlobalEisensteinRationalityFeAndMaassSelbergV2.Pairing

namespace GlobalSeries
open Matrix AdelicHN IsDedekindDomain
open scoped Matrix
noncomputable section
variable {A F : Type} [CommRing A] [Field F] {n r : ℕ}

theorem colour_mod {O : Subring A} {φ : F →+* A} {t : Aˣ}
    (hc : finiteCoding O) (ha : additiveApprox O φ t) (d : Aˣ) :
    ∃ (T : Type) (_ : Finite T) (c : A → T),
      ∀ x y, c x = c y → ∃ a : F, ∃ z ∈ O, x-y = φ a + d.val * z := by
  obtain ⟨N,_,h⟩ := ha d
  let u := t ^ (N+1)
  choose a z hz eq using h (N+1) (by omega)
  obtain ⟨T,hT,c,he⟩ := hc u.inv
  refine ⟨T,hT,fun x => c (z x),fun x y hxy =>
    ⟨a x - a y,_,he _ _ (hz x) (hz y) hxy,?_⟩⟩
  have aux (x : A) : x - φ (a x) = d.val * (u.inv * z x) := by
    rw [mul_left_comm,← show (x - φ (a x)) * u.val = d.val * z x from eq x,
      mul_left_comm,u.inv_val,mul_one]
  rw [map_sub,← sub_eq_iff_eq_add',← sub_sub_sub_comm,mul_sub,mul_sub,aux,aux]

lemma radical_diff {O : Subring A} {φ : F →+* A} {d : Aˣ}
    {K : Subgroup (H n A)} {g : H n A} (hd : absorbs O K g d)
    {X : Mat n A} (hx : Block r X)
    (he : ∀ i j, ∃ a : F, ∃ z ∈ O, X i j = φ a + d.val * z) :
    ∃ a b : radical A n r, a.val ∈ rationals φ n ∧
      b.val ∈ K.map (MulAut.conj g).toMonoidHom ∧ trans hx = a.val * b.val := by
  have hh (i j : Fin n) : ∃ a : F, ∃ z ∈ O,
      (¬ (i.val < r ∧ r ≤ j.val) → a = 0 ∧ z = 0) ∧ X i j = φ a + d.val * z := by
    by_cases h : i.val < r ∧ r ≤ j.val
    · obtain ⟨a,z,hz,e⟩ := he i j
      exact ⟨a,z,hz,fun hn => (hn h).elim,e⟩
    exact ⟨0,0,O.zero_mem,fun _ => ⟨rfl,rfl⟩,by simp [hx i j h]⟩
  choose a z hz h0 h using hh
  let Y := Matrix.of a
  let Z := Matrix.of z
  have hy : Block r Y := fun i j hn => (h0 i j hn).1
  have hZ : Block r Z := fun i j hn => (h0 i j hn).2
  have hs : Block r (Y.map φ) := fun i j hn => by simp [hy _ _ hn]
  have hta : GeneralLinearGroup.map φ (trans hy) = trans hs := by
    apply Units.ext
    change (1+Y).map φ = 1 + Y.map φ
    ext i j
    simp [Matrix.one_apply,apply_ite φ]
  have hmem {M : Mat n A} (hm : Block r M) : trans hm ∈ radical A n r := by
    rw [radical_eq]
    exact ⟨M,hm,rfl⟩
  refine ⟨⟨_,hmem hs⟩,⟨_,hmem (hZ.scale d.val)⟩,⟨_,hta⟩,?_,?_⟩
  · have e := hd r Z hZ hz 1 (Subgroup.one_mem _)
    rw [mul_one] at e
    refine ⟨_,e,?_⟩
    change g * (g⁻¹ * trans (hZ.scale d.val) * g) * g⁻¹ = trans (hZ.scale d.val)
    group
  · change trans hx = trans hs * trans (hZ.scale d.val)
    rw [trans_add]
    apply Units.ext
    change 1 + X = 1 + (Y.map φ + d.val • Z)
    exact congrArg (1 + ·) (Matrix.ext fun i j => h i j)

def averageGroup {G : Type} [Group G] (Γ K N : Subgroup G) (g : G) :=
  Γ.comap N.subtype ⊔ (K.map (MulAut.conj g).toMonoidHom).comap N.subtype

set_option maxHeartbeats 600000 in
theorem finite_average {O : Subring A} {φ : F →+* A} {t : Aˣ}
    (hc : finiteCoding O) (ha : additiveApprox O φ t)
    (hd : denominatorProperty O) (hu : unitProperty O)
    (K : Subgroup (H n A)) (hK : (K.subgroupOf (compactGroup O n)).FiniteIndex)
    (r : ℕ) (g : H n A) :
    Finite (radical A n r ⧸ averageGroup (rationals φ n) K (radical A n r) g) := by
  classical
  obtain ⟨d,hd⟩ := absorbs_level O hd hu K hK g
  obtain ⟨T,hT,c,he⟩ := colour_mod hc ha d
  let N := radical A n r
  let B := averageGroup (rationals φ n) K N g
  let J := N ⧸ B
  have rep (x : J) : ∃ X : Mat n A, ∃ h : Block r X, x.out.val = trans h :=
    (show x.out.val ∈ transGroup A n r from (le_of_eq radical_eq) x.out.property)
  choose X hx ex using rep
  apply Finite.of_injective (fun x : J => fun i j => c (X x i j))
  intro x y hxy
  have hb : Block r (-(X x) + X y) := (hx x).neg.add (hx y)
  have e : (x.out⁻¹ * y.out).val = trans hb := by
    rw [Subgroup.coe_mul,Subgroup.coe_inv,ex,ex]
    rw [show (trans (hx x))⁻¹ = trans (hx x).neg from Units.ext rfl,trans_add]
  obtain ⟨a,b,ha,hb',eq⟩ := radical_diff (φ := φ) hd hb (fun i j => by
    rw [Matrix.add_apply,Matrix.neg_apply,neg_add_eq_sub]
    exact he _ _ (congrFun (congrFun hxy i) j).symm)
  have h1 : a ∈ B := (le_sup_left : (rationals φ n).comap N.subtype ≤ B) ha
  have h2 : b ∈ B :=
    (le_sup_right : (K.map (MulAut.conj g).toMonoidHom).comap N.subtype ≤ B) hb'
  have h : x.out⁻¹ * y.out ∈ B := by
    rw [show x.out⁻¹ * y.out = a*b from Subtype.ext (e.trans eq)]
    exact B.mul_mem h1 h2
  exact (QuotientGroup.out_eq' x).symm.trans
    ((QuotientGroup.eq.mpr h).trans (QuotientGroup.out_eq' y))

end
end GlobalSeries