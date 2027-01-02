-- Adapted from community proof Conjectures.LanglandsBridges.V4InnerCenterCompactDegreeLattice.CenterOfHv4.
-- Source revision 53c4652e341906435b0aae45885bd5a229d2afa3, original SHA256 80cdb4f09d647b6f31b34a39336e27a2774a07cc2f55c84e4800bb333799fb70.
-- Adjusted import paths for the LiuV4 assembly.
import Mathlib
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.Picard
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.Center
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.CenterPart2
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.CenterPart3
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.CenterPart4
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.EqsGroup
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.CenterOfHv
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.CenterOfHv2
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.CenterOfHv3
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4TorusGlobalWeilReciprocity.Degree

noncomputable section
namespace ICCDL
open MvPolynomial
open scoped Matrix

section CentralEqs

/-- Characterization of `g₀ ∈ G(E)` commuting with a `ZMod p`-basis `b` of `span(G(K₀))`:
it is diagonal, constant on `w`-fibers, equal to `TcV.T w t₀` for some `t₀ : Fin r → Eˣ`,
and satisfies `TcV.ev t₀ d.1 = 1` for every `d ∈ D`. -/
lemma central_of_comm_G_eqs (p n r : ℕ) [Fact p.Prime]
    {S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ)}
    {w : Fin n → TcV.X r} {D : Finset (TcV.X r × TcV.X r)}
    {B : Type} [Field B] [CharP B p] [IsAlgClosed B]
    {G : Subgroup (Matrix (Fin n) (Fin n) B)ˣ}
    (hS : ∀ g, g ∈ G ↔ ∀ q ∈ S, eval₂ (Int.castRingHom B) (cdMat g.val g.inv) q = 0)
    (hmd : RPar.Roots.Shape G w D)
    {m : ℕ} (b : Fin m → Matrix (Fin n) (Fin n) (ZMod p))
    {K₁ : Type} [Field K₁] [Fintype K₁] [Algebra (ZMod p) K₁]
    (hb_K1 : ∀ k, (b k).map (algebraMap (ZMod p) K₁) ∈
      Submodule.span K₁ {M : Matrix (Fin n) (Fin n) K₁ |
        ∃ g : (Matrix (Fin n) (Fin n) K₁)ˣ,
          (∀ q ∈ S, eval₂ (Int.castRingHom K₁) (cdMat g.val g.inv) q = 0) ∧ g.val = M})
    (hb_span_all : ∀ (E : Type) [Field E] [CharP E p] (g : (Matrix (Fin n) (Fin n) E)ˣ),
      (∀ q ∈ S, eval₂ (Int.castRingHom E) (cdMat g.val g.inv) q = 0) →
      g.val ∈ Submodule.span E (Set.range fun k => (b k).map (ZMod.castHom (dvd_refl p) E)) ∧
      g.inv ∈ Submodule.span E (Set.range fun k => (b k).map (ZMod.castHom (dvd_refl p) E)))
    {E : Type} [Field E] [CharP E p]
    {g0 : (Matrix (Fin n) (Fin n) E)ˣ}
    (hg0 : ∀ q ∈ S, eval₂ (Int.castRingHom E) (cdMat g0.val g0.inv) q = 0)
    (hcomm : ∀ k : Fin m, Commute g0.val ((b k).map (ZMod.castHom (dvd_refl p) E))) :
    ∃ t0 : Fin r → Eˣ, g0.val = TcV.T w t0 ∧ ∀ d ∈ D, TcV.ev t0 d.1 = 1 := by
  classical
  letI : Algebra (ZMod p) B := ZMod.algebra B p
  let liftZ : ZMod p → ℤ := fun c => (c.val : ℤ)
  have hlift_cast : ∀ (R : Type) [Field R] [CharP R p] (c : ZMod p),
      Int.castRingHom R (liftZ c) = ZMod.castHom (dvd_refl p) R c := fun R _ _ c => by
    have h1 : Int.castRingHom R (c.val : ℤ) = (c.val : R) := by simp
    have h2 : ZMod.castHom (dvd_refl p) R c = (c.val : R) := by
      have hc : (c.val : ZMod p) = c := ZMod.natCast_zmod_val c
      rw [← hc, map_natCast, ZMod.natCast_zmod_val]
    exact h1.trans h2.symm
  let commEq : Fin m → Fin n → Fin n → MvPolynomial (Bool × Fin n × Fin n) ℤ := fun k i j =>
    (∑ l : Fin n, X (true, i, l) * C (liftZ (b k l j))) -
    (∑ l : Fin n, C (liftZ (b k i l)) * X (true, l, j))
  let SZ : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ) :=
    S ∪ {q | ∃ k i j, commEq k i j = q}
  have hcomm_ev : ∀ (R : Type) [Field R] [CharP R p] (g : (Matrix (Fin n) (Fin n) R)ˣ)
      (k : Fin m) (i j : Fin n),
      eval₂ (Int.castRingHom R) (cdMat g.val g.inv) (commEq k i j) =
      (g.val * (b k).map (ZMod.castHom (dvd_refl p) R) -
       (b k).map (ZMod.castHom (dvd_refl p) R) * g.val) i j := fun R _ _ g k i j => by
    have hevC : ∀ z : ZMod p, eval₂ (Int.castRingHom R) (cdMat g.val g.inv) (C (liftZ z)) =
        ZMod.castHom (dvd_refl p) R z := fun z => (eval₂_C _ _ _).trans (hlift_cast R z)
    simp only [commEq, eval₂_sub, eval₂_sum, eval₂_mul, eval₂_X, hevC, cdMat, ite_true,
      Matrix.sub_apply, Matrix.mul_apply, Matrix.map_apply]
  let ZG : Subgroup (Matrix (Fin n) (Fin n) B)ˣ := Subgroup.center G |>.map G.subtype
  have hSZ : ∀ g, g ∈ ZG ↔ ∀ q ∈ SZ, eval₂ (Int.castRingHom B) (cdMat g.val g.inv) q = 0 := by
    intro g
    constructor
    · rintro ⟨⟨g', hg'⟩, hcent, rfl⟩ q (hqS | ⟨k, i, j, rfl⟩)
      · exact (hS g').mp hg' q hqS
      · change eval₂ (Int.castRingHom B) (cdMat g'.val g'.inv) (commEq k i j) = 0
        rw [hcomm_ev B g' k i j]
        -- b k lies in span_B G(B) via K₁ → B.
        let ιK1 : K₁ →ₐ[ZMod p] B :=
          IsAlgClosed.lift (R := ZMod p) (S := K₁) (M := B)
        have hmem_spanG : ∀ M ∈ Submodule.span K₁ {M : Matrix (Fin n) (Fin n) K₁ |
            ∃ u : (Matrix (Fin n) (Fin n) K₁)ˣ,
              (∀ q ∈ S, eval₂ (Int.castRingHom K₁) (cdMat u.val u.inv) q = 0) ∧ u.val = M},
            Commute g'.val (M.map ιK1.toRingHom) := fun M hM => by
          refine Submodule.span_induction ?_ (by simp [Commute, SemiconjBy])
            (fun a c _ _ ha hc => by
              rw [show (a + c).map ιK1.toRingHom = a.map ιK1.toRingHom + c.map ιK1.toRingHom by ext x y; simp]
              exact ha.add_right hc)
            (fun c a _ ha => by
              rw [show (c • a).map ιK1.toRingHom = ιK1 c • a.map ιK1.toRingHom by ext x y; simp]
              exact ha.smul_right _) hM
          rintro _ ⟨u, hu, rfl⟩
          let uB : (Matrix (Fin n) (Fin n) B)ˣ :=
            ⟨u.val.map ιK1.toRingHom, u.inv.map ιK1.toRingHom,
              by ext x y
                 have h := congrArg (fun M : Matrix (Fin n) (Fin n) K₁ => ιK1 (M x y)) u.val_inv
                 simp only [Matrix.mul_apply, map_sum, map_mul] at h
                 by_cases hxy : x = y <;> simpa [Matrix.mul_apply, Matrix.one_apply, hxy] using h,
              by ext x y
                 have h := congrArg (fun M : Matrix (Fin n) (Fin n) K₁ => ιK1 (M x y)) u.inv_val
                 simp only [Matrix.mul_apply, map_sum, map_mul] at h
                 by_cases hxy : x = y <;> simpa [Matrix.mul_apply, Matrix.one_apply, hxy] using h⟩
          have huB : uB ∈ G := (hS uB).mpr fun q hq => by
            have h0 : ιK1.toRingHom (eval₂ (Int.castRingHom K₁) (cdMat u.val u.inv) q) = 0 := by
              change ιK1 _ = 0; rw [hu q hq, map_zero]
            rw [hom_eval₂] at h0
            have hcomp : ιK1.toRingHom.comp (Int.castRingHom K₁) = Int.castRingHom B := RingHom.ext_int _ _
            have hcd : (fun z => ιK1.toRingHom (cdMat u.val u.inv z)) = cdMat uB.val uB.inv :=
              funext fun ⟨bl, x, y⟩ => by cases bl <;> rfl
            rw [hcomp, hcd] at h0; exact h0
          have hc := congrArg (fun u : G => u.val.val) (Subgroup.mem_center_iff.mp hcent ⟨uB, huB⟩)
          exact hc.symm
        have heq_b : ((b k).map (algebraMap (ZMod p) K₁)).map ιK1.toRingHom =
            (b k).map (ZMod.castHom (dvd_refl p) B) := by
          ext x y; simp only [Matrix.map_apply]
          exact congrFun (congrArg DFunLike.coe (RingHom.ext_zmod
            (ιK1.toRingHom.comp (algebraMap (ZMod p) K₁)) (ZMod.castHom (dvd_refl p) B))) _
        have hck := hmem_spanG _ (hb_K1 k)
        rw [heq_b] at hck
        have := sub_eq_zero.mpr hck.eq
        exact congrArg (fun M : Matrix (Fin n) (Fin n) B => M i j) this
    · intro hq
      have hgG : g ∈ G := (hS g).mpr fun q hqS => hq q (Or.inl hqS)
      refine ⟨⟨g, hgG⟩, Subgroup.mem_center_iff.mpr fun ⟨h, hh⟩ => Subtype.ext (Units.ext ?_), rfl⟩
      have hspan := (hb_span_all B h ((hS h).mp hh)).1
      have hc_mat : Commute h.val g.val := by
        refine Submodule.span_induction ?_ (by simp [Commute, SemiconjBy])
          (fun a c _ _ ha hc => ha.add_left hc)
          (fun c a _ ha => ha.smul_left c) hspan
        rintro _ ⟨k, rfl⟩
        symm
        apply Matrix.ext; intro i j
        have h0 := hq _ (Or.inr ⟨k, i, j, rfl⟩)
        rw [hcomm_ev B g k i j] at h0
        exact sub_eq_zero.mp h0
      exact hc_mat.eq
  have hg0_SZ : ∀ q ∈ SZ, eval₂ (Int.castRingHom E) (cdMat g0.val g0.inv) q = 0 := by
    rintro q (hqS | ⟨k, i, j, rfl⟩)
    · exact hg0 q hqS
    · rw [hcomm_ev E g0 k i j, sub_eq_zero.mpr (hcomm k).eq]; rfl
  have hZ_torus : ∀ g ∈ ZG, ∃ t : Fin r → Bˣ, g.val = TcV.T w t ∧ ∀ d ∈ D, TcV.ev t d.1 = 1 := by
    rintro _ ⟨g, hg, rfl⟩
    exact (center_iff_torus hmd g).mp hg
  -- 1. g0 is diagonal.
  have hdiag : ∀ i j : Fin n, i ≠ j → g0.val i j = 0 := fun i j hij => by
    have hvan : ∀ g ∈ ZG, eval₂ (ZMod.castHom (dvd_refl p) B) (cdMat g.val g.inv)
        (X (true, i, j) : MvPolynomial (Bool × Fin n × Fin n) (ZMod p)) = 0 := fun g hg => by
      obtain ⟨t, ht, _⟩ := hZ_torus g hg
      simp [cdMat, ht, TcV.T, Matrix.diagonal_apply_ne _ hij]
    simpa [cdMat] using int_eqs_van p n hSZ hvan hg0_SZ
  -- 2. g0 has equal diagonal entries on each w-fiber.
  have hfib : ∀ i j : Fin n, w i = w j → g0.val i i = g0.val j j := fun i j hw => by
    have hvan : ∀ g ∈ ZG, eval₂ (ZMod.castHom (dvd_refl p) B) (cdMat g.val g.inv)
        (X (true, i, i) - X (true, j, j) : MvPolynomial (Bool × Fin n × Fin n) (ZMod p)) = 0 := fun g hg => by
      obtain ⟨t, ht, _⟩ := hZ_torus g hg
      simp [cdMat, ht, TcV.T, hw]
    exact sub_eq_zero.mp (by simpa [cdMat] using int_eqs_van p n hSZ hvan hg0_SZ)
  -- 3. Diagonal entries of g0 are invertible.
  have hu_ne : ∀ i : Fin n, g0.val i i ≠ 0 := fun i h0 => by
    have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) E => M i i) g0.val_inv
    simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [hdiag i j hj.symm, zero_mul]) (by simp), h0, zero_mul] at h1
    exact zero_ne_one h1
  let u : Fin n → Eˣ := fun i => Units.mk0 (g0.val i i) (hu_ne i)
  -- 4. Laurent monomial transfer lemma on ZG!
  have hlaurent : ∀ c : Fin n → ℤ,
      (∀ t : Fin r → Bˣ, (∀ d ∈ D, TcV.ev t d.1 = 1) → ∏ i : Fin n, TcV.ev t (w i) ^ c i = 1) →
      ∏ i : Fin n, u i ^ c i = 1 := fun c hc => by
    let cPos : Fin n → ℕ := fun i => (c i).toNat
    let cNeg : Fin n → ℕ := fun i => (-c i).toNat
    let f : MvPolynomial (Bool × Fin n × Fin n) (ZMod p) :=
      (∏ i : Fin n, X (true, i, i) ^ cPos i) - (∏ i : Fin n, X (true, i, i) ^ cNeg i)
    have hsplit : ∀ (R : Type) [Field R] (v : Fin n → Rˣ),
        (∏ i : Fin n, v i ^ c i = 1) ↔
        (∏ i : Fin n, (v i).val ^ cPos i) = (∏ i : Fin n, (v i).val ^ cNeg i) := fun R _ v => by
      have hterm : ∀ i : Fin n, v i ^ c i = v i ^ cPos i * (v i ^ cNeg i)⁻¹ := fun i => by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add]
        congr 1; dsimp [cPos, cNeg]; omega
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
      rw [mul_inv_eq_one, Units.ext_iff]
      simp [Units.val_pow_eq_pow_val]
    have hvan : ∀ g ∈ ZG, eval₂ (ZMod.castHom (dvd_refl p) B) (cdMat g.val g.inv) f = 0 := fun g hg => by
      obtain ⟨t, ht, hdt⟩ := hZ_torus g hg
      have heq := (hsplit B (fun i => TcV.ev t (w i))).mp (hc t hdt)
      have hv : ∀ i : Fin n, g.val i i = (TcV.ev t (w i)).val := fun i => by simp [ht, TcV.T]
      simpa [f, cdMat, map_sub, map_prod, map_pow, hv] using sub_eq_zero.mpr heq
    have hE := int_eqs_van p n hSZ hvan hg0_SZ
    have hEq : (∏ i : Fin n, (u i).val ^ cPos i) = (∏ i : Fin n, (u i).val ^ cNeg i) :=
      sub_eq_zero.mp (by simpa [f, cdMat, u, map_sub, map_prod, map_pow] using hE)
    exact (hsplit E u).mpr hEq
  -- 5. Construct t0 using hmd.2.2.2.1 (X is spanned by w i over ℤ).
  choose e_w he_w using fun k : Fin r => hmd.2.2.2.1 (Pi.single k 1)
  let t0 : Fin r → Eˣ := fun k => ∏ i : Fin n, u i ^ e_w k i
  have hprod_zpow_E : ∀ {α : Type} (s : Finset α) (x : Eˣ) (f : α → ℤ),
      ∏ a ∈ s, x ^ f a = x ^ ∑ a ∈ s, f a := fun s x f => by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add, ih]
  have hprod_zpow_B : ∀ {α : Type} (s : Finset α) (x : Bˣ) (f : α → ℤ),
      ∏ a ∈ s, x ^ f a = x ^ ∑ a ∈ s, f a := fun s x f => by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add, ih]
  have hpz_E : ∀ {α : Type} (s : Finset α) (f : α → Eˣ) (m : ℤ),
      (∏ a ∈ s, f a) ^ m = ∏ a ∈ s, f a ^ m := fun s f m => by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, mul_zpow, ih]
  have hpz_B : ∀ {α : Type} (s : Finset α) (f : α → Bˣ) (m : ℤ),
      (∏ a ∈ s, f a) ^ m = ∏ a ∈ s, f a ^ m := fun s f m => by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, mul_zpow, ih]
  have hev_t0 : ∀ x : TcV.X r, TcV.ev t0 x = ∏ i : Fin n, u i ^ (∑ k : Fin r, e_w k i * x k) := fun x => by
    unfold TcV.ev
    simp_rw [t0, hpz_E, ← zpow_mul]
    rw [Finset.prod_comm]
    exact Finset.prod_congr rfl fun i _ => hprod_zpow_E _ _ _
  have ht0_eq : ∀ i0 : Fin n, TcV.ev t0 (w i0) = u i0 := fun i0 => by
    rw [hev_t0]
    let c : Fin n → ℤ := fun i => (∑ k : Fin r, e_w k i * w i0 k) - if i = i0 then 1 else 0
    have hc : ∏ i : Fin n, u i ^ c i = 1 := hlaurent c fun t _ => by
      have h1 : ∏ i : Fin n, TcV.ev t (w i) ^ (∑ k : Fin r, e_w k i * w i0 k) = TcV.ev t (w i0) := by
        unfold TcV.ev
        simp_rw [hpz_B, ← zpow_mul]
        rw [Finset.prod_comm]
        refine Finset.prod_congr rfl fun k _ => ?_
        rw [hprod_zpow_B]
        congr 1
        have hsum : ∑ i : Fin n, w i k * ∑ l : Fin r, e_w l i * w i0 l =
            ∑ l : Fin r, (∑ i : Fin n, e_w l i * w i k) * w i0 l := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by ring
        rw [hsum, Finset.sum_eq_single k]
        · have := (he_w k k).symm; simp [Pi.single_apply] at this; rw [this, one_mul]
        · intro l _ hlk; have := (he_w l k).symm; simp [Pi.single_apply, hlk.symm] at this; rw [this, zero_mul]
        · intro h; exact absurd (Finset.mem_univ k) h
      have h2 : ∏ i : Fin n, TcV.ev t (w i) ^ c i =
          (∏ i : Fin n, TcV.ev t (w i) ^ (∑ k : Fin r, e_w k i * w i0 k)) * (TcV.ev t (w i0))⁻¹ := by
        have hsp : ∀ i : Fin n, TcV.ev t (w i) ^ c i =
            TcV.ev t (w i) ^ (∑ k : Fin r, e_w k i * w i0 k) *
            (TcV.ev t (w i) ^ (if i = i0 then (1 : ℤ) else 0))⁻¹ := fun i => by
          dsimp [c]; rw [zpow_sub]
        simp_rw [hsp, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
        congr 1; congr 1
        rw [Finset.prod_eq_single i0 (fun i _ hi => by simp [hi]) (by simp)]; simp
      rw [h2, h1, mul_inv_cancel]
    have hsplit : ∏ i : Fin n, u i ^ c i =
        (∏ i : Fin n, u i ^ (∑ k : Fin r, e_w k i * w i0 k)) * (u i0)⁻¹ := by
      have hsp : ∀ i : Fin n, u i ^ c i =
          u i ^ (∑ k : Fin r, e_w k i * w i0 k) * (u i ^ (if i = i0 then (1 : ℤ) else 0))⁻¹ := fun i => by
        dsimp [c]; rw [zpow_sub]
      simp_rw [hsp, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
      congr 1; congr 1
      rw [Finset.prod_eq_single i0 (fun i _ hi => by simp [hi]) (by simp)]; simp
    exact mul_inv_eq_one.mp (hsplit.symm.trans hc)
  have ht0_D : ∀ d ∈ D, TcV.ev t0 d.1 = 1 := fun d hd => by
    rw [hev_t0]
    refine hlaurent (fun i => ∑ k : Fin r, e_w k i * d.1 k) fun t hdt => ?_
    have h1 : ∏ i : Fin n, TcV.ev t (w i) ^ (∑ k : Fin r, e_w k i * d.1 k) = TcV.ev t d.1 := by
      unfold TcV.ev
      simp_rw [hpz_B, ← zpow_mul]
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [hprod_zpow_B]
      congr 1
      have hsum : ∑ i : Fin n, w i k * ∑ l : Fin r, e_w l i * d.1 l =
          ∑ l : Fin r, (∑ i : Fin n, e_w l i * w i k) * d.1 l := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by ring
      rw [hsum, Finset.sum_eq_single k]
      · have := (he_w k k).symm; simp [Pi.single_apply] at this; rw [this, one_mul]
      · intro l _ hlk; have := (he_w l k).symm; simp [Pi.single_apply, hlk.symm] at this; rw [this, zero_mul]
      · intro h; exact absurd (Finset.mem_univ k) h
    rw [h1]; exact hdt d hd
  refine ⟨t0, ?_, ht0_D⟩
  ext i j
  by_cases hij : i = j
  · subst hij; simp [TcV.T, ht0_eq i, u]
  · simp [TcV.T, Matrix.diagonal_apply_ne _ hij, hdiag i j hij]

end CentralEqs

end ICCDL
