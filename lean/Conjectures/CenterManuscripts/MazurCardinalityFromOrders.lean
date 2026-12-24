import Mathlib

/- Source: Taoyu Zhu, Hilbert's Tenth Problem in Two Variables over the
   Rationals, §5, v7.2 (6a1c1f1dbf). We use Mathlib's finite abelian group
   structure theorem (Mathlib.GroupTheory.FiniteAbelian.Basic, Pierre-Alexandre
   Bazin) to lift maps on cyclic factors of a quotient. The splitting below
   separates a cyclic group of maximal order without assuming a classification
   of rational torsion groups. -/

namespace MazurLift
open AddMonoid

variable {G H K : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup K]

def Emb (G H : Type) [AddCommGroup G] [AddCommGroup H] : Prop :=
  ∃ f : G →+ H, Function.Injective f

theorem Emb.trans (a : Emb G H) (b : Emb H K) : Emb G K := by
  obtain ⟨f,hf⟩ := a
  obtain ⟨g,hg⟩ := b
  exact ⟨g.comp f, hg.comp hf⟩

theorem Emb.prod {D : Type} [AddCommGroup D] (a : Emb G H) (b : Emb K D) :
    Emb (G × K) (H × D) := by
  obtain ⟨f,hf⟩ := a
  obtain ⟨g,hg⟩ := b
  exact ⟨f.prodMap g, hf.prodMap hg⟩

theorem cyclic {n : ℕ} (x : G) (hx : addOrderOf x = n) : Emb (ZMod n) G := by
  refine ⟨ZMod.lift n ⟨zmultiplesHom G x, ?_⟩, ?_⟩
  · rw [zmultiplesHom_apply, natCast_zsmul, ← addOrderOf_dvd_iff_nsmul_eq_zero, hx]
  · apply (ZMod.lift_injective n).mpr
    intro k hk
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ← hx, addOrderOf_dvd_iff_zsmul_eq_zero]
    exact hk

theorem divides {n m : ℕ} (hm : m ≠ 0) (h : n ∣ m) : Emb (ZMod n) (ZMod m) := by
  apply cyclic ((m / n : ℕ) : ZMod m)
  rw [ZMod.addOrderOf_coe _ hm, Nat.gcd_eq_right (Nat.div_dvd_of_dvd h), Nat.div_div_self h hm]

variable [Finite G]

theorem lift_point (x : G) (h : addOrderOf x = exponent G)
    (a : G ⧸ AddSubgroup.zmultiples x) :
    ∃ y : G, QuotientAddGroup.mk' (AddSubgroup.zmultiples x) y = a ∧ addOrderOf a • y = 0 := by
  let U := AddSubgroup.zmultiples x
  let π := QuotientAddGroup.mk' U
  let d := addOrderOf a
  have hd : d ∣ exponent G :=
    (addOrder_dvd_exponent a).trans (AddGroup.exponent_quotient_dvd U)
  obtain ⟨c, hc⟩ := hd
  have hcn : (c : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by
    intro hz
    exact exponent_ne_zero_of_finite (G := G) (by rw [hc,hz,mul_zero]))
  obtain ⟨y,hy⟩ := QuotientAddGroup.mk'_surjective U a
  have hmem : d • y ∈ U := by
    apply (QuotientAddGroup.eq_zero_iff (N := U) _).mp
    change π (d • y) = 0
    rw [map_nsmul]
    change π y = a at hy
    rw [hy, ← addOrderOf_dvd_iff_nsmul_eq_zero]
  obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
  have hmul : ((c : ℤ) * k) • x = 0 := by
    rw [mul_smul, hk, natCast_zsmul, ← mul_smul, mul_comm c d, ← hc, exponent_nsmul_eq_zero]
  have hdiv := addOrderOf_dvd_iff_zsmul_eq_zero.mpr hmul
  rw [h, hc, Nat.cast_mul, mul_comm (d : ℤ) (c : ℤ)] at hdiv
  obtain ⟨t,ht⟩ := Int.dvd_of_mul_dvd_mul_left hcn hdiv
  refine ⟨y - t • x, ?_, ?_⟩
  · have hz : QuotientAddGroup.mk' U x = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.mem_zmultiples x)
    change QuotientAddGroup.mk' U (y - t • x) = a
    rw [map_sub, hy, map_zsmul, hz, smul_zero, sub_zero]
  · change d • (y - t • x) = 0
    rw [smul_sub, ← hk, ht, mul_smul, natCast_zsmul, sub_self]

theorem lift_cyclic (x : G) (h : addOrderOf x = exponent G)
    (n : ℕ) (f : ZMod n →+ G ⧸ AddSubgroup.zmultiples x) :
    ∃ g : ZMod n →+ G, ∀ z, QuotientAddGroup.mk' (AddSubgroup.zmultiples x) (g z) = f z := by
  obtain ⟨y,hy,hd⟩ := lift_point x h (f 1)
  have hn : addOrderOf (f 1) ∣ n := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero, ← map_nsmul, Nat.smul_one_eq_cast,
      ZMod.natCast_self, map_zero]
  have hz : zmultiplesHom G y n = 0 := by
    rw [zmultiplesHom_apply, natCast_zsmul, ← addOrderOf_dvd_iff_nsmul_eq_zero]
    exact (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hd).trans hn
  refine ⟨ZMod.lift n ⟨zmultiplesHom G y, hz⟩, ?_⟩
  intro z
  obtain ⟨k,rfl⟩ := ZMod.intCast_surjective z
  rw [ZMod.lift_coe]
  change QuotientAddGroup.mk' _ (k • y) = _
  rw [map_zsmul, hy, ← map_zsmul, zsmul_eq_mul, mul_one]

theorem lift_all (x : G) (h : addOrderOf x = exponent G) :
    ∃ s : (G ⧸ AddSubgroup.zmultiples x) →+ G,
      ∀ a, QuotientAddGroup.mk' (AddSubgroup.zmultiples x) (s a) = a := by
  classical
  let Q := G ⧸ AddSubgroup.zmultiples x
  let π := QuotientAddGroup.mk' (AddSubgroup.zmultiples x)
  obtain ⟨ι, _, n, _, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' Q
  let f := fun i => e.symm.toAddMonoidHom.comp (DirectSum.of (fun i => ZMod (n i)) i)
  choose g hg using fun i => lift_cyclic x h (n i) (f i)
  let t := DirectSum.toAddMonoid g
  have he : π.comp t = e.symm.toAddMonoidHom := by
    apply DirectSum.addHom_ext
    intro i z
    change π (DirectSum.toAddMonoid g (DirectSum.of _ i z)) = _
    rw [DirectSum.toAddMonoid_of]
    exact hg i z
  refine ⟨t.comp e.toAddMonoidHom, fun a => ?_⟩
  change (π.comp t) (e a) = a
  rw [he]
  exact e.symm_apply_apply a

theorem peel (G : Type) [AddCommGroup G] [Finite G] :
    ∃ (Q : Type) (_ : AddCommGroup Q) (_ : Finite Q),
      exponent Q ∣ exponent G ∧ Nat.card G = Nat.card Q * exponent G ∧
      Emb (ZMod (exponent G) × Q) G := by
  obtain ⟨x, hx⟩ := exists_addOrderOf_eq_exponent (ExponentExists.of_finite (G := G))
  let U := AddSubgroup.zmultiples x
  let π := QuotientAddGroup.mk' U
  obtain ⟨s, hs⟩ := lift_all x hx
  have hu : Nat.card U = exponent G := (Nat.card_zmultiples x).trans hx
  let φ : ZMod (exponent G) ≃+ U :=
    (ZMod.ringEquivCongr hu.symm).toAddEquiv.trans
      (zmodAddCyclicAddEquiv (G := U) inferInstance)
  let i := U.subtype.comp φ.toAddMonoidHom
  have hzero (z : ZMod (exponent G)) : π (i z) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr (φ z).property
  refine ⟨G ⧸ U, inferInstance, inferInstance, AddGroup.exponent_quotient_dvd U,
    by rw [U.card_eq_card_quotient_mul_card_addSubgroup, hu], i.coprod s, ?_⟩
  rintro ⟨a,b⟩ ⟨c,d⟩ he
  change i a + s b = i c + s d at he
  have hq := congrArg π he
  have hπ (z : G ⧸ U) : π (s z) = z := hs z
  rw [map_add, map_add, hzero, hzero, hπ, hπ, zero_add, zero_add] at hq
  subst d
  have hi : Function.Injective i := U.subtype_injective.comp φ.injective
  exact Prod.ext (hi (add_right_cancel he)) rfl

theorem divisor_emb (G : Type) [AddCommGroup G] [Finite G] {n : ℕ}
    (hn : n ∣ exponent G) : Emb (ZMod n) G := by
  obtain ⟨x, hx⟩ := exists_addOrderOf_eq_exponent (ExponentExists.of_finite (G := G))
  exact (divides exponent_ne_zero_of_finite hn).trans (cyclic x hx)

omit [Finite G] in
theorem card_small {A : Type} [AddCommGroup A] [Finite A] (j : Emb A G)
    (bound : exponent A ≤ 10 ∨ exponent A = 12)
    (two : ∀ f : (ZMod 2 × ZMod 2 × ZMod 2) →+ G, ¬ Function.Injective f)
    (square : ∀ n ∈ ([3,4,5,7] : List ℕ), ∀ f : (ZMod n × ZMod n) →+ G,
      ¬ Function.Injective f)
    (large : ∀ n ∈ ([10,12] : List ℕ), ∀ f : (ZMod 2 × ZMod n) →+ G,
      ¬ Function.Injective f) : Nat.card A ≤ 16 := by
  obtain ⟨Q, iQ, fQ, hd, hcard, hsplit⟩ := peel A
  have hm : exponent A ≠ 0 := exponent_ne_zero_of_finite
  have hn : exponent Q ≠ 0 := exponent_ne_zero_of_finite
  have upper := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hd
  have prohib (n : ℕ) (mem : n ∈ ([3,4,5,7] : List ℕ)) : ¬ n ∣ exponent Q := by
    intro h
    obtain ⟨f,hf⟩ := ((divides hm (h.trans hd)).prod (divisor_emb Q h)).trans
      (hsplit.trans j)
    exact square n mem f hf
  have n11 : exponent Q ≠ 11 := by
    intro e
    rw [e] at hd
    omega
  have hsmall : exponent Q = 1 ∨ exponent Q = 2 := by
    have h3 := prohib 3 (by decide)
    have h4 := prohib 4 (by decide)
    have h5 := prohib 5 (by decide)
    have h7 := prohib 7 (by decide)
    have check : ∀ i : Fin 13, i.val ≠ 0 → i.val ≠ 11 → ¬ 3 ∣ i.val → ¬ 4 ∣ i.val →
        ¬ 5 ∣ i.val → ¬ 7 ∣ i.val → i.val = 1 ∨ i.val = 2 := by decide
    exact check ⟨exponent Q, by omega⟩ hn n11 h3 h4 h5 h7
  rw [hcard]
  rcases hsmall with h1 | h2
  · have card1 : Nat.card Q = 1 :=
      Nat.card_eq_one_iff_unique.mpr ⟨exp_eq_one_iff.mp h1, inferInstance⟩
    rw [card1, one_mul]
    omega
  have heven : 2 ∣ exponent A := h2 ▸ hd
  have hex : exponent A ≤ 8 := by
    by_contra hu
    have mem : exponent A ∈ ([10,12] : List ℕ) := by simp; omega
    let e : (ZMod 2 × ZMod (exponent A)) ≃+ (ZMod (exponent A) × ZMod 2) := AddEquiv.prodComm
    have swap : Emb (ZMod 2 × ZMod (exponent A)) (ZMod (exponent A) × ZMod 2) :=
      ⟨e.toAddMonoidHom, e.injective⟩
    have z : Emb (ZMod 2) Q := divisor_emb Q (by rw [h2])
    obtain ⟨f,hf⟩ := (swap.trans ((divides hm (dvd_refl _)).prod z)).trans (hsplit.trans j)
    exact large _ mem f hf
  obtain ⟨S, iS, fS, he, hq, hsplit'⟩ := peel Q
  have hS : exponent S = 1 := by
    rw [h2] at he
    rcases (Nat.dvd_prime Nat.prime_two).mp he with h | h
    · exact h
    have i : Emb (ZMod 2) (ZMod (exponent Q)) := divides hn (by rw [h2])
    have b : Emb (ZMod 2) S := divisor_emb S (by rw [h])
    have c : Emb (ZMod 2 × ZMod 2) Q := (i.prod b).trans hsplit'
    obtain ⟨f,hf⟩ := ((divides hm heven).prod c).trans (hsplit.trans j)
    exact (two f hf).elim
  have cardS : Nat.card S = 1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨exp_eq_one_iff.mp hS, inferInstance⟩
  rw [hq, cardS, one_mul, h2]
  omega

end MazurLift

theorem Conjectures.CenterManuscripts.MazurCardinalityFromOrders : (by
  classical
  exact ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], let G := E.toAffine.Point; let T := {P : G | ∃ n : ℕ, 0 < n ∧ n • P = 0}; (T.Finite) → (∀ P : E.toAffine.Point, 0 < addOrderOf P → (addOrderOf P ≤ 10 ∨ addOrderOf P = 12)) → ((∀ f : (ZMod 2 × ZMod 2 × ZMod 2) →+ G, ¬ Function.Injective f) ∧ (∀ n ∈ ([3,4,5,7] : List ℕ), (∀ f : (ZMod n × ZMod n) →+ G, ¬ Function.Injective f))) → (∀ n ∈ ([10,12] : List ℕ), (∀ f : (ZMod 2 × ZMod n) →+ G, ¬ Function.Injective f)) → (T.ncard ≤ 16)) := by
  classical
  intro E iE G T hf orders no large
  let A := AddCommGroup.torsion G
  have hT : T = (A : Set G) := by
    ext x
    exact isOfFinAddOrder_iff_nsmul_eq_zero.symm.trans (AddCommGroup.mem_torsion x).symm
  rw [hT] at hf ⊢
  let : Finite A := hf.to_subtype
  rw [← Nat.card_coe_set_eq]
  change Nat.card A ≤ 16
  refine MazurLift.card_small (A := A) (G := G) ⟨A.subtype, A.subtype_injective⟩ ?_
    no.1 no.2 large
  obtain ⟨x, hx⟩ := AddMonoid.exists_addOrderOf_eq_exponent
    (AddMonoid.ExponentExists.of_finite (G := A))
  have eq := (addOrderOf_injective A.subtype A.subtype_injective x).trans hx
  rw [← eq]
  exact orders _ (by rw [eq]; exact Nat.pos_of_ne_zero AddMonoid.exponent_ne_zero_of_finite)
