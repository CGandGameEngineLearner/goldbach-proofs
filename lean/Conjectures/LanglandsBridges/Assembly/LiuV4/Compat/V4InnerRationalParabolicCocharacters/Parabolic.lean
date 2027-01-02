-- Adapted from the community proof Conjectures.LanglandsBridges.V4InnerRationalParabolicCocharacters.Parabolic in this repository.
-- Source revision 8fa8704ccaa999656a23ab15358d4ac9da0cd956, original Git blob 407301b0904abced3c5e37767446743325dae034.
-- Import paths point to the compatible assembly copies. C3 is named PinOnlyC3 to avoid a declaration collision.
import Mathlib
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4RationalParabolicRadicalConjugacy
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4InnerRationalParabolicCocharacters.Alg

namespace IRPC
noncomputable section
open MvPolynomial Matrix Filter
open ResearchSupport.Defs.Ramanujan.PinOnlyC3
open FL PinLines RPar RPar.Roots LiuWeyl LiuWeyl.WY LiuWeyl.WG LiuWeyl.WC LiuWeyl.WN PinBundle

section Helpers
variable {n r : ℕ} {B : Type} [Field B]

lemma entriesInv_eq_pt (z : (Matrix (Fin n) (Fin n) B)ˣ) :
    entriesInv z = TcV.pt z.val z.inv := by
  funext ⟨t, i, j⟩
  cases t <;> rfl

lemma pair_add_l (x y z : TcV.X r) :
    TcV.pair (x + y) z = TcV.pair x z + TcV.pair y z :=
  TcV.pair_add x y z

lemma pair_add_r (x y z : TcV.X r) :
    TcV.pair x (y + z) = TcV.pair x y + TcV.pair x z := by
  rw [TcV.pair_comm, TcV.pair_add, TcV.pair_comm y, TcV.pair_comm z]

lemma pair_sub_l (x y z : TcV.X r) :
    TcV.pair (x - y) z = TcV.pair x z - TcV.pair y z :=
  RPar.Roots.pair_sub x y z

lemma pair_sub_r (x y z : TcV.X r) :
    TcV.pair x (y - z) = TcV.pair x y - TcV.pair x z := by
  rw [TcV.pair_comm, RPar.Roots.pair_sub, TcV.pair_comm y, TcV.pair_comm z]

lemma pair_smul_l (c : ℤ) (x y : TcV.X r) :
    TcV.pair (c • x) y = c * TcV.pair x y :=
  TcV.pair_smul c x y

lemma pair_smul_r (c : ℤ) (x y : TcV.X r) :
    TcV.pair x (c • y) = c * TcV.pair x y := by
  rw [TcV.pair_comm, TcV.pair_smul, TcV.pair_comm y]

lemma zpow_unique [Infinite B] {a b : ℤ} (h : ∀ c : Bˣ, c ^ a = c ^ b) : a = b := by
  by_contra hne
  have hd : 0 < (a - b).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)
  let P : Polynomial B := Polynomial.X ^ (a - b).natAbs - Polynomial.C 1
  have hP0 : P ≠ 0 := by
    intro h0
    have := congrArg Polynomial.natDegree h0
    rw [Polynomial.natDegree_zero] at this
    dsimp only [P] at this
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by
      rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; exact hd),
      Polynomial.natDegree_X_pow] at this
    omega
  have hroots : ∀ u ∈ (Set.univ \ ({0} : Set B)), P.IsRoot u := by
    intro u hu
    let c : Bˣ := Units.mk0 u (Set.mem_singleton_iff.not.mp hu.2)
    have h1 : c ^ (a - b) = 1 := by rw [zpow_sub c, h c, mul_inv_cancel]
    have h2 : c ^ (a - b).natAbs = 1 := by
      rcases Int.natAbs_eq (a - b) with he | he
      · rw [he, zpow_natCast] at h1; exact h1
      · rw [he, zpow_neg c, zpow_natCast, inv_eq_one] at h1; exact h1
    rw [Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    have hv := congrArg Units.val h2
    rw [Units.val_pow_eq_pow_val, Units.val_one] at hv
    exact sub_eq_zero.mpr hv
  exact hP0 (P.eq_zero_of_infinite_isRoot ((Set.infinite_univ.sdiff (Set.finite_singleton 0)).mono hroots))

lemma prod_zpow_sum {ι A : Type} [CommGroup A] (s : Finset ι) (c : A) (f : ι → ℤ) :
    ∏ i ∈ s, c ^ f i = c ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add c]

lemma wg_finite {G : Set (Matrix (Fin n) (Fin n) B)}
    (hG : GroupData G) : Finite ↥(WY.WG hG) := by
  classical
  have hf : (WY.W G).Finite := WY.w_finite hG
  let _ : Finite ↥(WY.W G) := hf.to_subtype
  refine Finite.of_injective (fun σ : ↥(WY.WG hG) =>
    (⟨fun t => (σ.val t).val, ?_⟩ : WY.W G)) ?_
  · obtain ⟨g, hg⟩ := σ.property
    refine ⟨g, funext fun t => ?_⟩
    exact congrArg (fun e => (e t).val) hg
  · intro σ1 σ2 heq
    apply Subtype.ext; apply Equiv.ext; intro t
    exact Subtype.ext (congrFun (congrArg Subtype.val heq) t)

lemma act_add_co {G : Set (Matrix (Fin n) (Fin n) B)} (hG : GroupData G)
    (σ : ↥(WY.WG hG)) (a b : WY.Co G) :
    (WY.act σ ⟨a.val + b.val, fun c => by
      have ha := a.property c; have hb := b.property c
      have hm := (hG.group _ ha).2.2 _ hb
      have heq : WY.pt (a.val + b.val) c = WY.pt a.val c * WY.pt b.val c := by
        simp [WY.pt, Matrix.diagonal_mul_diagonal, zpow_add c]
      rwa [heq]⟩).val = (WY.act σ a).val + (WY.act σ b).val := rfl

lemma act_zsmul_co {G : Set (Matrix (Fin n) (Fin n) B)} (hG : GroupData G)
    (σ : ↥(WY.WG hG)) (k : ℤ) (a : WY.Co G) :
    (WY.act σ ⟨k • a.val, fun c => by
      have ha := a.property (c ^ k)
      have heq : WY.pt (k • a.val) c = WY.pt a.val (c ^ k) := by
        ext i j; simp only [WY.pt, Matrix.diagonal_apply, Pi.smul_apply, smul_eq_mul,
          ← zpow_mul c]
      rwa [heq]⟩).val = k • (WY.act σ a).val := rfl

end Helpers

section Bridges
variable {n r : ℕ} {B : Type} [Field B] [IsAlgClosed B]
variable {G H : Subgroup (Matrix (Fin n) (Fin n) B)ˣ}
variable {w : Fin n → TcV.X r} {D : Finset (TcV.X r × TcV.X r)}

lemma zero_iff_van (H : Subgroup (Matrix (Fin n) (Fin n) B)ˣ) (f : MvPolynomial (TcV.Z n) B) :
    (∀ x ∈ H, eval (TcV.pt x.val x.inv) f = 0) ↔ ∀ x ∈ H, eval (entriesInv x) f = 0 :=
  Iff.rfl

lemma closed_iff (H : Subgroup (Matrix (Fin n) (Fin n) B)ˣ) :
    (∀ x : (Matrix (Fin n) (Fin n) B)ˣ,
      (∀ f, (∀ y ∈ H, eval (TcV.pt y.val y.inv) f = 0) → eval (TcV.pt x.val x.inv) f = 0) →
      x ∈ H) ↔ ZClosed H :=
  Iff.rfl

lemma conn_iff (H : Subgroup (Matrix (Fin n) (Fin n) B)ˣ) :
    (∀ f g, (∀ x ∈ H, eval (TcV.pt x.val x.inv) (f * g) = 0) →
      (∀ x ∈ H, eval (TcV.pt x.val x.inv) f = 0) ∨
      (∀ x ∈ H, eval (TcV.pt x.val x.inv) g = 0)) ↔ ZIrreducible H := by
  constructor
  · intro hc p q ⟨x, hx, hpx⟩ ⟨y, hy, hqy⟩
    by_contra! hall
    have hmul : ∀ z ∈ H, eval (TcV.pt z.val z.inv) (p * q) = 0 := fun z hz => by
      rw [map_mul]
      by_cases h : eval (TcV.pt z.val z.inv) p = 0
      · rw [h, zero_mul]
      · have hq0 := hall z hz (by rwa [entriesInv_eq_pt z])
        rw [← entriesInv_eq_pt z, hq0, mul_zero]
    rcases hc p q hmul with hp0 | hq0
    · exact hpx (by rw [entriesInv_eq_pt x]; exact hp0 x hx)
    · exact hqy (by rw [entriesInv_eq_pt y]; exact hq0 y hy)
  · intro hi f g hfg
    by_contra! hne
    obtain ⟨⟨x, hx, hfx⟩, ⟨y, hy, hgy⟩⟩ := hne
    obtain ⟨z, hz, hfz, hgz⟩ := hi f g ⟨x, hx, by rwa [entriesInv_eq_pt x]⟩ ⟨y, hy, by rwa [entriesInv_eq_pt y]⟩
    rw [entriesInv_eq_pt z] at hfz hgz
    exact mul_ne_zero hfz hgz (by simpa [map_mul] using hfg z hz)

lemma closed_WG_iff (H : Subgroup (Matrix (Fin n) (Fin n) B)ˣ) (hzc : ZClosed H) :
    WG.closed (TcV.pts H) := by
  intro x hx hp
  refine ⟨hx.unit, hzc hx.unit fun f hf => ?_, rfl⟩
  have he := TcV.vanPair hp hx f hf
  rw [TcV.pairEv, MvPolynomial.aeval_eq_eval, ← hx.unit_spec, TcV.un_inv] at he
  exact he

lemma irred_WG_of_ZIrred (H : Subgroup (Matrix (Fin n) (Fin n) B)ˣ) (hi : ZIrreducible H) :
    WG.irred (TcV.pts H) := by
  intro f g hv
  have hh := (TcV.van_up (G := H) (f * g)).mpr hv
  rw [map_mul] at hh
  exact ((conn_iff H).mpr hi _ _ hh).imp (TcV.van_up (G := H) f).mp (TcV.van_up (G := H) g).mp

/-- Clear all negative-slot (inverse matrix) variables using adjugate / det. -/
def detPoly (B : Type) [CommRing B] (n : ℕ) : MvPolynomial (Fin n × Fin n) B :=
  Matrix.det (Matrix.of fun i j : Fin n => X (i, j))

def adjPoly (B : Type) [CommRing B] (n : ℕ) (i j : Fin n) : MvPolynomial (Fin n × Fin n) B :=
  (Matrix.of fun a b : Fin n => X (a, b)).adjugate i j

lemma eval_detPoly (x : Matrix (Fin n) (Fin n) B) :
    eval (WG.coords x) (detPoly B n) = x.det := by
  unfold detPoly
  have hmap : (eval (WG.coords x)).mapMatrix (Matrix.of fun i j : Fin n => X (i, j)) = x := by
    ext i j; simp [WG.coords]
  have h := (RingHom.map_det (eval (WG.coords x)) (Matrix.of fun i j : Fin n => X (i, j))).symm
  rw [hmap] at h; exact h.symm

lemma eval_adjPoly (x : Matrix (Fin n) (Fin n) B) (i j : Fin n) :
    eval (WG.coords x) (adjPoly B n i j) = x.adjugate i j := by
  unfold adjPoly
  have hmap : (eval (WG.coords x)).mapMatrix (Matrix.of fun a b : Fin n => X (a, b)) = x := by
    ext a b; simp [WG.coords]
  have h := (RingHom.map_adjugate (eval (WG.coords x)) (Matrix.of fun a b : Fin n => X (a, b))).symm
  rw [hmap] at h
  exact (congrArg (fun M : Matrix (Fin n) (Fin n) B => M i j) h).symm

def clearDet (f : MvPolynomial (TcV.Z n) B) : WG.P B n :=
  let d := f.totalDegree
  ∑ s ∈ f.support,
    C (f.coeff s) *
      detPoly B n ^ (d - ∑ z ∈ s.support, if z.1 then 0 else s z) *
      ∏ z ∈ s.support,
        (if z.1 then X z.2 else adjPoly B n z.2.1 z.2.2) ^ (s z)

lemma eval_clearDet (x : (Matrix (Fin n) (Fin n) B)ˣ) (f : MvPolynomial (TcV.Z n) B) :
    eval (WG.coords x.val) (clearDet f) =
      x.val.det ^ f.totalDegree * eval (TcV.pt x.val x.inv) f := by
  have hd_ne : x.val.det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp x.isUnit)
  have hinv_eq : ∀ i j, x.inv i j = x.val.det⁻¹ * x.val.adjugate i j := by
    intro i j
    rw [show x.inv = x.val⁻¹ from (TcV.un_inv x).symm, Matrix.inv_def]
    simp [Matrix.smul_apply]
  unfold clearDet
  rw [map_sum, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  simp only [map_mul, map_pow, map_prod, eval_C, eval_detPoly]
  let k := ∑ z ∈ s.support, if z.1 then 0 else s z
  have hkle : k ≤ f.totalDegree := by
    have h1 : k ≤ ∑ z ∈ s.support, s z := Finset.sum_le_sum fun z _ => by split_ifs <;> omega
    exact h1.trans (Finset.le_sup (f := fun t => t.sum fun _ e => e) hs)
  have hprod : ∏ z ∈ s.support,
      eval (WG.coords x.val) (if z.1 then X z.2 else adjPoly B n z.2.1 z.2.2) ^ s z =
      x.val.det ^ k * ∏ z ∈ s.support, (TcV.pt x.val x.inv z) ^ s z := by
    have hstep : ∀ z ∈ s.support,
        eval (WG.coords x.val) (if z.1 then X z.2 else adjPoly B n z.2.1 z.2.2) ^ s z =
        x.val.det ^ (if z.1 then 0 else s z) * (TcV.pt x.val x.inv z) ^ s z := by
      rintro ⟨_ | _, i, j⟩ _
      · simp only [Bool.false_eq_true, ↓reduceIte, eval_adjPoly, TcV.pt, hinv_eq, mul_pow]
        rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hd_ne, one_pow, one_mul]
      · simp [TcV.pt, WG.coords]
    rw [Finset.prod_congr rfl hstep, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hprod]
  calc f.coeff s * x.val.det ^ (f.totalDegree - k) *
        (x.val.det ^ k * ∏ z ∈ s.support, (TcV.pt x.val x.inv z) ^ s z)
    = (x.val.det ^ (f.totalDegree - k) * x.val.det ^ k) *
        (f.coeff s * ∏ z ∈ s.support, (TcV.pt x.val x.inv z) ^ s z) := by ring
    _ = x.val.det ^ f.totalDegree *
        (f.coeff s * ∏ z ∈ s.support, (TcV.pt x.val x.inv z) ^ s z) := by
          rw [← pow_add, Nat.sub_add_cancel hkle]

lemma ZIrred_of_irred_WG (H : Subgroup (Matrix (Fin n) (Fin n) B)ˣ) (hi : WG.irred (TcV.pts H)) :
    ZIrreducible H := by
  rw [← conn_iff]
  intro f g hfg
  have hmul : WG.zero (TcV.pts H) (clearDet f * clearDet g) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [map_mul, eval_clearDet, eval_clearDet]
    have h0 : eval (TcV.pt x.val x.inv) f * eval (TcV.pt x.val x.inv) g = 0 := by
      simpa [map_mul] using hfg x hx
    calc x.val.det ^ f.totalDegree * eval (TcV.pt x.val x.inv) f *
          (x.val.det ^ g.totalDegree * eval (TcV.pt x.val x.inv) g)
      = x.val.det ^ f.totalDegree * x.val.det ^ g.totalDegree *
          (eval (TcV.pt x.val x.inv) f * eval (TcV.pt x.val x.inv) g) := by ring
      _ = 0 := by rw [h0, mul_zero]
  rcases hi _ _ hmul with hf | hg
  · left; intro x hx
    have h0 := hf x.val ⟨x, hx, rfl⟩
    rw [eval_clearDet] at h0
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _
      (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp x.isUnit)))
  · right; intro x hx
    have h0 := hg x.val ⟨x, hx, rfl⟩
    rw [eval_clearDet] at h0
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _
      (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp x.isUnit)))

lemma ZClosed_of_WG (H : Subgroup (Matrix (Fin n) (Fin n) B)ˣ) (hc : WG.closed (TcV.pts H)) :
    ZClosed H := by
  intro x hx
  have hmem : x.val ∈ TcV.pts H := by
    apply hc x.val x.isUnit
    intro p hp
    have h1 := hx (TcV.up p) fun y hy => by
      have hp' := (TcV.van_up (G := H) p).mpr hp
      rw [entriesInv_eq_pt y]; exact hp' y hy
    change eval (fun i : Fin n × Fin n => x.val i.1 i.2) p = 0
    simpa [TcV.up, eval_rename, Function.comp_def, entriesInv] using h1
  obtain ⟨y, hy, hye⟩ := hmem
  exact (Units.ext hye : y = x) ▸ hy

lemma shape_to_model (hm : Shape G w D) : PinBundle.Model G w D :=
  hm

lemma shape_geom (hm : Shape G w D) : GeomReductive G :=
  PinLines.geom (shape_to_model hm)

lemma shape_torus (hm : Shape G w D) :
    ∃ T : TorusChart r G, ∀ t, (T.t t).val = TcV.T w t :=
  PinLines.torus (shape_to_model hm)

lemma shape_high_eq_parabolic (hm : Shape G w D) (e : Fin n → ℤ) :
    TcV.pts (let P : Subgroup (Matrix (Fin n) (Fin n) B)ˣ :=
      { carrier := {x | x ∈ G ∧ WN.High e 0 x.val}
        one_mem' := ⟨G.one_mem, highOne e⟩
        mul_mem' := fun hx hy => ⟨G.mul_mem hx.1 hy.1, hx.2.mul hy.2⟩
        inv_mem' := fun {g} hg => ⟨G.inv_mem hg.1, by
          change WN.High e 0 g.inv
          rw [show g.inv = g.val⁻¹ from (TcV.un_inv g).symm]
          exact hg.2.inv g.isUnit⟩ }; P) =
    RPar.parabolic (TcV.pts G) e := by
  ext x; constructor
  · rintro ⟨g, ⟨hg, hh⟩, rfl⟩; exact ⟨⟨g, hg, rfl⟩, hh⟩
  · rintro ⟨⟨g, hg, rfl⟩, hh⟩; exact ⟨g, ⟨hg, hh⟩, rfl⟩

end Bridges

section Subgroups
variable {n r : ℕ} {B : Type} [Field B] [IsAlgClosed B]
variable {G : Subgroup (Matrix (Fin n) (Fin n) B)ˣ}

def parabSub (G : Subgroup (Matrix (Fin n) (Fin n) B)ˣ) (e : Fin n → ℤ) :
    Subgroup (Matrix (Fin n) (Fin n) B)ˣ where
  carrier := {x | x ∈ G ∧ ∀ i j, e i < e j → x.val i j = 0}
  one_mem' := ⟨G.one_mem, fun i j h => Matrix.one_apply_ne (fun eq => h.ne (congrArg e eq))⟩
  mul_mem' := fun hx hy => ⟨G.mul_mem hx.1 hy.1, by
    have := ((high_iff e _).mpr hx.2).mul ((high_iff e _).mpr hy.2)
    exact (high_iff e _).mp this⟩
  inv_mem' := fun {x} hx => ⟨G.inv_mem hx.1, by
    have hh := ((high_iff e _).mpr hx.2).inv x.isUnit
    change ∀ i j, e i < e j → x.inv i j = 0
    rw [show x.inv = x.val⁻¹ from (TcV.un_inv x).symm]
    exact (high_iff e _).mp hh⟩

def radSub (G : Subgroup (Matrix (Fin n) (Fin n) B)ˣ) (e : Fin n → ℤ) :
    Subgroup (Matrix (Fin n) (Fin n) B)ˣ where
  carrier := {x | x ∈ G ∧ ∀ i j, e i ≤ e j → x.val i j = (1 : Matrix (Fin n) (Fin n) B) i j}
  one_mem' := ⟨G.one_mem, fun _ _ _ => rfl⟩
  mul_mem' := fun hx hy => ⟨G.mul_mem hx.1 hy.1, by
    have := (((deep_iff e _).mpr hx.2).prod ((deep_iff e _).mpr hy.2) (by decide)).1
    exact (deep_iff e _).mp this⟩
  inv_mem' := fun {x} hx => ⟨G.inv_mem hx.1, by
    have hi := ((deep_iff e _).mpr hx.2).inv (by decide)
    change ∀ i j, e i ≤ e j → x.inv i j = (1 : Matrix (Fin n) (Fin n) B) i j
    rw [show x.inv = x.val⁻¹ from (TcV.un_inv x).symm]
    exact (deep_iff e _).mp hi⟩

def leviSub (G : Subgroup (Matrix (Fin n) (Fin n) B)ˣ) (e : Fin n → ℤ) :
    Subgroup (Matrix (Fin n) (Fin n) B)ˣ where
  carrier := {x | x ∈ G ∧ LiuWeyl.WG.block e x.val}
  one_mem' := ⟨G.one_mem, fun i j h => Matrix.one_apply_ne (fun eq => h (congrArg e eq))⟩
  mul_mem' := fun hx hy => ⟨G.mul_mem hx.1 hy.1, blk_mul hx.2 hy.2⟩
  inv_mem' := fun {x} hx => ⟨G.inv_mem hx.1, by
    change LiuWeyl.WG.block e x.inv
    rw [show x.inv = x.val⁻¹ from (TcV.un_inv x).symm]
    exact blk_inv hx.2 x.isUnit⟩

lemma parabSub_closed (hG : ZClosed G) (e : Fin n → ℤ) : ZClosed (parabSub G e) := by
  intro x hx
  refine ⟨hG x fun f hf => hx f fun y hy => hf y hy.1, fun i j hij => ?_⟩
  simpa [entriesInv] using hx (X (true, i, j)) fun y hy => by
    simpa [entriesInv] using hy.2 i j hij

lemma radSub_closed (hG : ZClosed G) (e : Fin n → ℤ) : ZClosed (radSub G e) := by
  intro x hx
  refine ⟨hG x fun f hf => hx f fun y hy => hf y hy.1, fun i j hij => ?_⟩
  have := hx (X (true, i, j) - C ((1 : Matrix (Fin n) (Fin n) B) i j)) fun y hy => by
    simp [entriesInv, hy.2 i j hij]
  simpa [entriesInv, sub_eq_zero] using this

lemma leviSub_closed (hG : ZClosed G) (e : Fin n → ℤ) : ZClosed (leviSub G e) := by
  intro x hx
  refine ⟨hG x fun f hf => hx f fun y hy => hf y hy.1, fun i j hij => ?_⟩
  simpa [entriesInv] using hx (X (true, i, j)) fun y hy => by simpa [entriesInv] using hy.2 i j hij

lemma radSub_le_parabSub (e : Fin n → ℤ) : radSub G e ≤ parabSub G e := fun _ hx =>
  ⟨hx.1, fun i j hij => by
    rw [hx.2 i j hij.le, Matrix.one_apply_ne (fun eq => hij.ne (congrArg e eq))]⟩

lemma radSub_normal_parabSub (e : Fin n → ℤ) : NormalIn (radSub G e) (parabSub G e) := by
  refine ⟨radSub_le_parabSub e, fun g hg x hx => ?_⟩
  refine ⟨G.mul_mem (G.mul_mem hg.1 hx.1) (G.inv_mem hg.1), ?_⟩
  have h1 : WN.High e 0 g.val := (high_iff e _).mpr hg.2
  have h2 : deep e 1 x.val := (deep_iff e _).mpr hx.2
  have h3 : WN.High e 0 g.inv := by
    rw [show g.inv = g.val⁻¹ from (TcV.un_inv g).symm]
    exact h1.inv g.isUnit
  have hsub : WN.High e 1 (g.val * (x.val - 1) * g.inv) := by
    simpa only [zero_add, add_zero] using (h1.mul h2).mul h3
  apply (deep_iff e _).mp
  have : (g * x * g⁻¹).val - 1 = g.val * (x.val - 1) * g.inv := by
    change g.val * x.val * g.inv - 1 = _
    rw [mul_sub, sub_mul, mul_one, g.val_inv]
  change WN.High e 1 ((g * x * g⁻¹).val - 1)
  rw [this]; exact hsub

lemma radSub_unip (e : Fin n → ℤ) {x : (Matrix (Fin n) (Fin n) B)ˣ} (hx : x ∈ radSub G e) :
    (x.val - 1) ^ n = 0 := by
  have hcard : ∀ (k : ℕ) (a b : Fin n), 0 < k → ((x.val - 1) ^ k) a b ≠ 0 →
      e b < e a ∧ k ≤ (Finset.univ.filter fun t : Fin n => e b < e t ∧ e t ≤ e a).card := by
    intro k; induction k with
    | zero => intro _ _ hk; omega
    | succ k ih =>
      intro a b _ hne
      rw [pow_succ, Matrix.mul_apply] at hne
      obtain ⟨t, _, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have h1 := left_ne_zero_of_mul ht
      have h2 := right_ne_zero_of_mul ht
      have hbt : e b < e t := by
        by_contra hle; push Not at hle
        exact h2 (by rw [Matrix.sub_apply, hx.2 t b hle, sub_self])
      by_cases hk0 : k = 0
      · subst hk0
        simp only [pow_zero, Matrix.one_apply] at h1
        have hat : a = t := by by_contra h; exact h1 (ite_eq_right h)
        subst hat
        exact ⟨hbt, Finset.one_le_card.mpr ⟨a, by simp [hbt]⟩⟩
      · obtain ⟨hta, hk⟩ := ih a t (by omega) h1
        have hsub : (Finset.univ.filter fun u : Fin n => e t < e u ∧ e u ≤ e a) ⊂
            (Finset.univ.filter fun u : Fin n => e b < e u ∧ e u ≤ e a) := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun u hu => ?_, fun heq => ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; omega
          · have htmem : t ∈ Finset.univ.filter fun u : Fin n => e b < e u ∧ e u ≤ e a := by
              simp [hbt, hta.le]
            rw [← heq] at htmem; simp at htmem
        have hlt := Finset.card_lt_card hsub
        exact ⟨lt_trans hbt hta, by omega⟩
  by_cases h0 : n = 0
  · ext i; exact Fin.elim0 (h0 ▸ i)
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
    ext i j
    by_contra hne
    have h1 := (hcard n i j (by omega) hne).2
    have h2 : (Finset.univ.filter fun t : Fin n => e j < e t ∧ e t ≤ e i).card < n := by
      have : j ∉ Finset.univ.filter fun t : Fin n => e j < e t ∧ e t ≤ e i := by simp
      have hss : (Finset.univ.filter fun t : Fin n => e j < e t ∧ e t ≤ e i) ⊂ Finset.univ :=
        Finset.ssubset_univ_iff.mpr fun heq => this (by rw [heq]; exact Finset.mem_univ j)
      have := Finset.card_lt_card hss
      simp only [Finset.card_univ, Fintype.card_fin] at this
      exact this
    omega

/-- Block diagonal projection from parabSub G e to leviSub G e. -/
def blockMat (e : Fin n → ℤ) (x : Matrix (Fin n) (Fin n) B) : Matrix (Fin n) (Fin n) B :=
  Matrix.of fun i j => if e i = e j then x i j else 0

lemma blockMat_one (e : Fin n → ℤ) : blockMat e (1 : Matrix (Fin n) (Fin n) B) = 1 := by
  ext i j; by_cases hij : i = j <;> simp [blockMat, hij, Matrix.one_apply]

lemma blockMat_mul (e : Fin n → ℤ) {x y : Matrix (Fin n) (Fin n) B}
    (hx : ∀ i j, e i < e j → x i j = 0) (hy : ∀ i j, e i < e j → y i j = 0) :
    blockMat e (x * y) = blockMat e x * blockMat e y := by
  ext i j
  simp only [blockMat, Matrix.of_apply, Matrix.mul_apply]
  split_ifs with hij
  · refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h1 : e i = e k
    · simp [h1, h1.symm.trans hij]
    · simp only [h1, ↓reduceIte, zero_mul]
      rcases lt_or_gt_of_ne h1 with hlt | hgt
      · rw [hx i k hlt, zero_mul]
      · rw [hy k j (by omega), mul_zero]
  · refine (Finset.sum_eq_zero fun k _ => ?_).symm
    by_cases h1 : e i = e k
    · have h2 : e k ≠ e j := fun h => hij (h1.trans h)
      simp [h2]
    · simp [h1]

lemma blockMat_mem_G {e : Fin n → ℤ} (hm : WY.co (TcV.pts G) e)
    (hc : ZClosed G) {x : (Matrix (Fin n) (Fin n) B)ˣ} (hx : x ∈ parabSub G e) :
    ∃ y ∈ leviSub G e, y.val = blockMat e x.val ∧ y.inv = blockMat e x.inv := by
  have hinv_hi : ∀ i j, e i < e j → x.inv i j = 0 := by
    rw [show x.inv = x.val⁻¹ from (TcV.un_inv x).symm]
    exact (high_iff e _).mp (((high_iff e _).mpr hx.2).inv x.isUnit)
  have h1 : blockMat e x.val * blockMat e x.inv = 1 := by
    rw [← blockMat_mul e hx.2 hinv_hi, x.val_inv, blockMat_one]
  have h2 : blockMat e x.inv * blockMat e x.val = 1 := by
    rw [← blockMat_mul e hinv_hi hx.2, x.inv_val, blockMat_one]
  let y : (Matrix (Fin n) (Fin n) B)ˣ := ⟨blockMat e x.val, blockMat e x.inv, h1, h2⟩
  have hyG : y ∈ G := by
    apply hc y
    intro f hf
    -- Polynomial t ↦ f(scaled e x t, scaled e x.inv t) vanishes for all t ≠ 0, hence at t = 0.
    let ptZ : TcV.Z n → Polynomial B := fun z =>
      if z.1 then Polynomial.C (x.val z.2.1 z.2.2) * Polynomial.X ^ (e z.2.1 - e z.2.2).toNat
      else Polynomial.C (x.inv z.2.1 z.2.2) * Polynomial.X ^ (e z.2.1 - e z.2.2).toNat
    let P : Polynomial B := eval₂ Polynomial.C ptZ f
    have hPeval : ∀ t : Bˣ, P.eval t.val = 0 := by
      intro t
      have hconj : ∃ g ∈ G, g.val = WY.pt e t * x.val * (WY.pt e t)⁻¹ ∧
          g.inv = WY.pt e t * x.inv * (WY.pt e t)⁻¹ := by
        obtain ⟨u, hu, he⟩ := hm t
        refine ⟨u * x * u⁻¹, G.mul_mem (G.mul_mem hu hx.1) (G.inv_mem hu), ?_, ?_⟩
        · change u.val * x.val * u.inv = _
          rw [show u.inv = u.val⁻¹ from (TcV.un_inv u).symm, he]
        · have hinv_eq : (u * x * u⁻¹).inv = u.val * x.inv * u.inv :=
            congrArg Units.val (show (u * x * u⁻¹)⁻¹ = u * x⁻¹ * u⁻¹ by group)
          rw [hinv_eq, show u.inv = u.val⁻¹ from (TcV.un_inv u).symm, he]
      obtain ⟨g, hg, hgv, hgi⟩ := hconj
      have hfg := hf g hg
      have heq_p : P.eval t.val = eval (TcV.pt g.val g.inv) f := by
        unfold P
        rw [← Polynomial.coe_evalRingHom, eval₂_comp_left]
        have : (Polynomial.evalRingHom t.val).comp Polynomial.C = RingHom.id B := by
          ext c; simp
        rw [this]
        change eval (fun z => (ptZ z).eval t.val) f = eval (TcV.pt g.val g.inv) f
        refine congrArg (fun φ => eval φ f) (funext fun ⟨b, i, j⟩ => ?_)
        have hdiag (a : Matrix (Fin n) (Fin n) B) (ha : ∀ i j, e i < e j → a i j = 0) :
            a i j * t.val ^ (e i - e j).toNat = (WY.pt e t * a * (WY.pt e t)⁻¹) i j := by
          rw [show (WY.pt e t)⁻¹ = WY.pt e t⁻¹ by
            rw [Matrix.inv_eq_right_inv]; ext p q
            simp only [WY.pt, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
            split_ifs
            · rw [inv_zpow t, ← Units.val_mul, mul_inv_cancel, Units.val_one]
            · rfl]
          simp only [WY.pt, Matrix.diagonal_mul, Matrix.mul_diagonal]
          by_cases hij : e i < e j
          · rw [ha i j hij]; simp
          · have hnn : 0 ≤ e i - e j := by omega
            have hpow : ((t ^ e i : Bˣ) : B) * ((t⁻¹ ^ e j : Bˣ) : B) =
                t.val ^ (e i - e j).toNat := by
              rw [inv_zpow t, ← zpow_neg t, ← Units.val_mul, ← zpow_add t, ← sub_eq_add_neg]
              conv_lhs => rw [← Int.toNat_of_nonneg hnn]
              rw [zpow_natCast, Units.val_pow_eq_pow_val]
            calc a i j * t.val ^ (e i - e j).toNat
              = a i j * (((t ^ e i : Bˣ) : B) * ((t⁻¹ ^ e j : Bˣ) : B)) := by rw [hpow]
              _ = ((t ^ e i : Bˣ) : B) * a i j * ((t⁻¹ ^ e j : Bˣ) : B) := by ring
        cases b
        · simp only [ptZ, TcV.pt, Bool.false_eq_true, ↓reduceIte, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, hgi]
          exact hdiag x.inv hinv_hi
        · simp only [ptZ, TcV.pt, ↓reduceIte, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, hgv]
          exact hdiag x.val hx.2
      rw [heq_p, ← entriesInv_eq_pt g]; exact hfg
    have hP0 : P = 0 := P.eq_zero_of_infinite_isRoot ((Set.infinite_univ.sdiff
      (Set.finite_singleton (0 : B))).mono fun u hu => by
        exact hPeval (Units.mk0 u hu.2))
    have h0 := congrArg (Polynomial.eval 0) hP0
    simp only [Polynomial.eval_zero] at h0
    have hev0 : P.eval 0 = eval (TcV.pt y.val y.inv) f := by
      unfold P
      rw [← Polynomial.coe_evalRingHom, eval₂_comp_left]
      have : (Polynomial.evalRingHom (0 : B)).comp Polynomial.C = RingHom.id B := by
        ext c; simp
      rw [this]
      change eval (fun z => (ptZ z).eval 0) f = eval (TcV.pt y.val y.inv) f
      refine congrArg (fun φ => eval φ f) (funext fun ⟨b, i, j⟩ => ?_)
      have hzero (a : Matrix (Fin n) (Fin n) B) (ha : ∀ i j, e i < e j → a i j = 0) :
          a i j * (0 : B) ^ (e i - e j).toNat = blockMat e a i j := by
        by_cases heq : e i = e j
        · simp [blockMat, heq]
        · simp only [blockMat, Matrix.of_apply, heq, ↓reduceIte]
          rcases lt_or_gt_of_ne heq with hlt | hgt
          · rw [ha i j hlt, zero_mul]
          · rw [zero_pow (by omega), mul_zero]
      cases b
      · simp only [ptZ, TcV.pt, Bool.false_eq_true, ↓reduceIte, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        exact hzero x.inv hinv_hi
      · simp only [ptZ, TcV.pt, ↓reduceIte, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        exact hzero x.val hx.2
    rw [entriesInv_eq_pt y, ← hev0]
    exact h0
  refine ⟨y, ⟨hyG, fun i j hne => by
    change blockMat e x.val i j = 0
    simp [blockMat, hne]⟩, rfl, rfl⟩

lemma radSub_irred {e : Fin n → ℤ} (hm : WY.co (TcV.pts G) e) :
    ZIrreducible (radSub G e) := by
  let S : Set (Matrix (Fin n) (Fin n) B)ˣ :=
    {x | x ∈ radSub G e}
  -- For any x ∈ radSub G e, the affine line φ_x(t) = pt e t * x * pt e t⁻¹ lies in radSub G e
  -- and connects 1 (at t=0) to x (at t=1).
  have hcurve (x : (Matrix (Fin n) (Fin n) B)ˣ) (hx : x ∈ radSub G e) :
      ∃ φ : B → (Matrix (Fin n) (Fin n) B)ˣ,
        φ 0 = 1 ∧ φ 1 = x ∧ (∀ t, φ t ∈ radSub G e) ∧
        (∀ z : TcV.Z n, ∃ q : Polynomial B, ∀ t, TcV.pt (φ t).val (φ t).inv z = q.eval t) := by
    have hxd := (deep_iff e x.val).mpr hx.2
    have hxi := hxd.inv (by decide)
    have hxe : ∀ i j, e i ≤ e j → x.inv i j = (1 : Matrix (Fin n) (Fin n) B) i j := by
      rw [show x.inv = x.val⁻¹ from (TcV.un_inv x).symm]
      exact (deep_iff e _).mp hxi
    let Mφ (a : Matrix (Fin n) (Fin n) B) (t : B) : Matrix (Fin n) (Fin n) B :=
      Matrix.of fun i j =>
        if i = j then 1 else a i j * t ^ (e i - e j).toNat
    have hMφ_mul (a b : Matrix (Fin n) (Fin n) B)
        (ha : ∀ i j, e i ≤ e j → a i j = (1 : Matrix (Fin n) (Fin n) B) i j)
        (hb : ∀ i j, e i ≤ e j → b i j = (1 : Matrix (Fin n) (Fin n) B) i j) (t : B) :
        Mφ a t * Mφ b t = Mφ (a * b) t := by
      ext i j
      simp only [Mφ, Matrix.mul_apply, Matrix.of_apply]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hki
          by_cases h1 : e i ≤ e k
          · have := ha i k h1; rw [Matrix.one_apply_ne (Ne.symm hki)] at this; simp [hki.symm, this]
          · have := hb k i (by omega); rw [Matrix.one_apply_ne hki] at this; simp [hki, this]
        · intro h; exact absurd (Finset.mem_univ i) h
      · simp only [hij, ↓reduceIte]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases h1 : i = k
        · subst h1; simp [ha i i le_rfl, hij]
        · by_cases h2 : k = j
          · subst h2; simp [h1, hb k k le_rfl]
          · simp only [h1, h2, ↓reduceIte]
            by_cases hlt1 : e i ≤ e k
            · have := ha i k hlt1; rw [Matrix.one_apply_ne h1] at this; simp [this]
            · by_cases hlt2 : e k ≤ e j
              · have := hb k j hlt2; rw [Matrix.one_apply_ne h2] at this; simp [this]
              · rw [mul_mul_mul_comm, ← pow_add, show (e i - e k).toNat + (e k - e j).toNat =
                  (e i - e j).toNat by omega]
    have hMφ_one (t : B) : Mφ 1 t = 1 := by
      ext i j; simp only [Mφ, Matrix.of_apply, Matrix.one_apply]; split_ifs <;> simp
    have hinv_d : ∀ i j, e i ≤ e j → x.inv i j = (1 : Matrix (Fin n) (Fin n) B) i j := hxe
    let φ : B → (Matrix (Fin n) (Fin n) B)ˣ := fun t =>
      ⟨Mφ x.val t, Mφ x.inv t,
       by rw [hMφ_mul x.val x.inv hx.2 hinv_d, x.val_inv, hMφ_one],
       by rw [hMφ_mul x.inv x.val hinv_d hx.2, x.inv_val, hMφ_one]⟩
    have hφ_conj (t : Bˣ) : ∃ dt ∈ G, φ t.val = dt * x * dt⁻¹ := by
      obtain ⟨dt, hdt, he⟩ := hm t
      refine ⟨dt, hdt, Units.ext ?_⟩
      change Mφ x.val t.val = dt.val * x.val * dt.inv
      rw [show dt.inv = dt.val⁻¹ from (TcV.un_inv dt).symm, he]
      rw [show (WY.pt e t)⁻¹ = WY.pt e t⁻¹ by
        rw [Matrix.inv_eq_right_inv]; ext p q
        simp only [WY.pt, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
        split_ifs
        · rw [inv_zpow t, ← Units.val_mul, mul_inv_cancel, Units.val_one]
        · rfl]
      ext i j
      simp only [Mφ, Matrix.of_apply, WY.pt, Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases hij : i = j
      · subst hij
        rw [hx.2 i i le_rfl, Matrix.one_apply_eq, if_pos rfl, inv_zpow t, mul_one,
          ← Units.val_mul, mul_inv_cancel, Units.val_one]
      · simp only [hij, ↓reduceIte]
        by_cases hle : e i ≤ e j
        · rw [hx.2 i j hle, Matrix.one_apply_ne hij]; simp
        · have hnn : 0 ≤ e i - e j := by omega
          have hpow : ((t ^ e i : Bˣ) : B) * ((t⁻¹ ^ e j : Bˣ) : B) =
              t.val ^ (e i - e j).toNat := by
            rw [inv_zpow t, ← zpow_neg t, ← Units.val_mul, ← zpow_add t, ← sub_eq_add_neg]
            conv_lhs => rw [← Int.toNat_of_nonneg hnn]
            rw [zpow_natCast, Units.val_pow_eq_pow_val]
          calc x.val i j * t.val ^ (e i - e j).toNat
            = x.val i j * (((t ^ e i : Bˣ) : B) * ((t⁻¹ ^ e j : Bˣ) : B)) := by rw [hpow]
            _ = ((t ^ e i : Bˣ) : B) * x.val i j * ((t⁻¹ ^ e j : Bˣ) : B) := by ring
    refine ⟨φ, ?_, ?_, ?_, ?_⟩
    · apply Units.ext; ext i j
      change Mφ x.val 0 i j = (1 : Matrix (Fin n) (Fin n) B) i j
      simp only [Mφ, Matrix.of_apply, Matrix.one_apply]
      by_cases hij : i = j
      · simp [hij]
      · simp only [hij, ↓reduceIte]
        by_cases hle : e i ≤ e j
        · rw [hx.2 i j hle, Matrix.one_apply_ne hij, zero_mul]
        · rw [zero_pow (by omega), mul_zero]
    · apply Units.ext; ext i j
      change Mφ x.val 1 i j = x.val i j
      simp only [Mφ, Matrix.of_apply, one_pow, mul_one]
      split_ifs with hij
      · subst hij; rw [hx.2 i i le_rfl, Matrix.one_apply_eq]
      · rfl
    · intro t
      refine ⟨?_, fun i j hle => ?_⟩
      · by_cases ht : t = 0
        · subst ht; rw [show φ 0 = 1 from Units.ext (by
            change Mφ x.val 0 = 1
            ext i j; simp only [Mφ, Matrix.of_apply, Matrix.one_apply]
            by_cases hij : i = j
            · simp [hij]
            · simp only [hij, ↓reduceIte]
              by_cases hle : e i ≤ e j
              · rw [hx.2 i j hle, Matrix.one_apply_ne hij, zero_mul]
              · rw [zero_pow (by omega), mul_zero])]; exact G.one_mem
        · obtain ⟨dt, hdt, he⟩ := hφ_conj (Units.mk0 t ht)
          change φ (Units.mk0 t ht).val ∈ G
          rw [he]; exact G.mul_mem (G.mul_mem hdt hx.1) (G.inv_mem hdt)
      · change Mφ x.val t i j = (1 : Matrix (Fin n) (Fin n) B) i j
        simp only [Mφ, Matrix.of_apply, Matrix.one_apply]
        split_ifs with hij
        · rfl
        · rw [hx.2 i j hle, Matrix.one_apply_ne hij, zero_mul]
    · rintro ⟨_ | _, i, j⟩
      · refine ⟨if i = j then 1 else Polynomial.C (x.inv i j) * Polynomial.X ^ (e i - e j).toNat, fun t => ?_⟩
        simp only [TcV.pt, Bool.false_eq_true, ↓reduceIte]
        change Mφ x.inv t i j = _
        simp only [Mφ, Matrix.of_apply]; split_ifs <;> simp
      · refine ⟨if i = j then 1 else Polynomial.C (x.val i j) * Polynomial.X ^ (e i - e j).toNat, fun t => ?_⟩
        simp only [TcV.pt, ↓reduceIte]
        change Mφ x.val t i j = _
        simp only [Mφ, Matrix.of_apply]; split_ifs <;> simp
  intro p q ⟨x, hx, hpx⟩ ⟨y, hy, hqy⟩
  obtain ⟨φ, hφ0, hφ1, hφm, hφp⟩ := hcurve x hx
  obtain ⟨ψ, hψ0, hψ1, hψm, hψp⟩ := hcurve y hy
  -- Consider the two-variable polynomial P(s, t) = p(φ(s) * ψ(t)), Q(s, t) = q(φ(s) * ψ(t)).
  have hpoly (f : MvPolynomial (TcV.Z n) B) :
      ∃ F : MvPolynomial (Fin 2) B, ∀ s t : B,
        eval ![s, t] F = eval (TcV.pt (φ s * ψ t).val (φ s * ψ t).inv) f := by
    have hvar : ∀ z : TcV.Z n, ∃ Fz : MvPolynomial (Fin 2) B, ∀ s t : B,
        eval ![s, t] Fz = TcV.pt (φ s * ψ t).val (φ s * ψ t).inv z := by
      rintro ⟨_ | _, i, j⟩
      · refine ⟨∑ k : Fin n,
            ((hψp (false, i, k)).choose.eval₂ C (X 1)) *
            ((hφp (false, k, j)).choose.eval₂ C (X 0)), fun s t => ?_⟩
        have he1 (g : Polynomial B) (u : Fin 2) :
            eval ![s, t] (g.eval₂ C (X u)) = g.eval (![s, t] u) := by
          induction g using Polynomial.induction_on' with
          | add a b ha hb => simp [ha, hb]
          | monomial k c => simp
        have hinv_eq : (φ s * ψ t).inv = (ψ t).inv * (φ s).inv :=
          congrArg Units.val (show (φ s * ψ t)⁻¹ = (ψ t)⁻¹ * (φ s)⁻¹ by group)
        simp only [map_sum, map_mul, TcV.pt, Bool.false_eq_true, ↓reduceIte, hinv_eq,
          Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [he1, he1]
        simpa [TcV.pt] using congrArg₂ (· * ·)
          ((hψp (false, i, k)).choose_spec t).symm ((hφp (false, k, j)).choose_spec s).symm
      · refine ⟨∑ k : Fin n,
            ((hφp (true, i, k)).choose.eval₂ C (X 0)) *
            ((hψp (true, k, j)).choose.eval₂ C (X 1)), fun s t => ?_⟩
        have he1 (g : Polynomial B) (u : Fin 2) :
            eval ![s, t] (g.eval₂ C (X u)) = g.eval (![s, t] u) := by
          induction g using Polynomial.induction_on' with
          | add a b ha hb => simp [ha, hb]
          | monomial k c => simp
        simp only [map_sum, map_mul, TcV.pt, ↓reduceIte, Units.val_mul, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [he1, he1]
        simpa [TcV.pt] using congrArg₂ (· * ·)
          ((hφp (true, i, k)).choose_spec s).symm ((hψp (true, k, j)).choose_spec t).symm
    refine ⟨bind₁ (fun z => (hvar z).choose) f, fun s t => ?_⟩
    rw [← aeval_eq_eval, ← aeval_eq_eval]
    change (aeval ![s, t]) (aeval (fun z => (hvar z).choose) f) = _
    rw [comp_aeval_apply]
    refine congrArg (fun φ => aeval φ f) (funext fun z => ?_)
    rw [aeval_eq_eval]; exact (hvar z).choose_spec s t
  obtain ⟨P, hP⟩ := hpoly p
  obtain ⟨Q, hQ⟩ := hpoly q
  have hP0 : P ≠ 0 := fun h => hpx (by
    have := hP 1 0; rw [h, map_zero, hφ1, hψ0, mul_one] at this; exact this.symm)
  have hQ0 : Q ≠ 0 := fun h => hqy (by
    have := hQ 0 1; rw [h, map_zero, hφ0, hψ1, one_mul] at this; exact this.symm)
  have hPQ0 : P * Q ≠ 0 := mul_ne_zero hP0 hQ0
  have hnz : ∃ v : Fin 2 → B, eval v (P * Q) ≠ 0 := by
    by_contra! hall
    exact hPQ0 (MvPolynomial.funext fun v => by simp [hall v])
  obtain ⟨v, hv⟩ := hnz
  have hveq : ![v 0, v 1] = v := by funext i; fin_cases i <;> rfl
  rw [← hveq, map_mul, hP, hQ] at hv
  exact ⟨φ (v 0) * ψ (v 1), (radSub G e).mul_mem (hφm (v 0)) (hψm (v 1)),
    left_ne_zero_of_mul hv, right_ne_zero_of_mul hv⟩

end Subgroups

section BorelAndParabolic
variable {n r : ℕ} {B : Type} [Field B] [IsAlgClosed B]
variable {G : Subgroup (Matrix (Fin n) (Fin n) B)ˣ}
variable {w : Fin n → TcV.X r} {D : Finset (TcV.X r × TcV.X r)} {h : TcV.X r}

lemma parabSub_pts (e : Fin n → ℤ) : TcV.pts (parabSub G e) = RPar.parabolic (TcV.pts G) e := by
  ext x; constructor
  · rintro ⟨g, ⟨hg, hh⟩, rfl⟩; exact ⟨⟨g, hg, rfl⟩, (high_iff e _).mpr hh⟩
  · rintro ⟨⟨g, hg, rfl⟩, hh⟩; exact ⟨g, ⟨hg, (high_iff e _).mp hh⟩, rfl⟩

lemma leviSub_pts (e : Fin n → ℤ) : TcV.pts (leviSub G e) = RPar.blocks (TcV.pts G) e := by
  ext x; constructor
  · rintro ⟨g, ⟨hg, hb⟩, rfl⟩; exact ⟨⟨g, hg, rfl⟩, hb⟩
  · rintro ⟨⟨g, hg, rfl⟩, hb⟩; exact ⟨g, ⟨hg, hb⟩, rfl⟩

lemma parabSub_irred (hm : Shape G w D) (b : TcV.X r) :
    ZIrreducible (parabSub G (degree w b)) := by
  apply ZIrred_of_irred_WG
  rw [parabSub_pts]
  exact RPar.irr_parabolic (TcV.gd G) hm.irr hm.closed (hm.co b)

lemma leviSub_irred (hm : Shape G w D) (b : TcV.X r) :
    ZIrreducible (leviSub G (degree w b)) := by
  apply ZIrred_of_irred_WG
  rw [leviSub_pts]
  exact RPar.irr_block (TcV.gd G) hm.irr hm.closed (hm.co b)

lemma torus_closed_sub {T : TorusChart r G} (hc : ZClosed G) : ZClosed T.t.range := by
  intro x hx
  have hxG : x ∈ G := hc x fun f hf => hx f fun y hy => hf y (T.inside hy)
  refine T.maximal x hxG fun t => ?_
  ext i j
  have hcomm := hx ((∑ k : Fin n, X (true, i, k) * C ((T.t t).val k j)) -
      (∑ k : Fin n, C ((T.t t).val i k) * X (true, k, j))) fun y hy => by
    obtain ⟨s, rfl⟩ := hy
    have he : T.t s * T.t t = T.t t * T.t s := by rw [← map_mul, mul_comm, map_mul]
    have hij := congrArg (fun M : Matrix (Fin n) (Fin n) B => M i j)
      (congrArg Units.val he)
    simp only [map_sub, map_sum, map_mul, eval_X, eval_C, sub_eq_zero]
    simpa [entriesInv, Matrix.mul_apply] using hij
  simp only [map_sub, map_sum, map_mul, eval_X, eval_C, sub_eq_zero] at hcomm
  simpa [entriesInv, Matrix.mul_apply] using hcomm

lemma std_levi_eq_torus (hm : Shape G w D) (hr : Reg D h)
    {T : TorusChart r G} (ht : ∀ t, (T.t t).val = TcV.T w t) :
    leviSub G (degree w h) = T.t.range := by
  let L := leviSub G (degree w h)
  have hTL : T.t.range ≤ L := by
    rintro _ ⟨t, rfl⟩
    refine ⟨T.inside ⟨t, rfl⟩, fun i j hij => ?_⟩
    rw [ht t, TcV.T, Matrix.diagonal_apply_ne _ (fun he => hij (congrArg _ he))]
  refine le_antisymm ?_ hTL
  have hG := shape_geom hm
  let TL : TorusChart r L :=
    { t := T.t
      inside := hTL
      injective := T.injective
      regular := T.regular
      inverse := T.inverse
      maximal := fun g hg hc => T.maximal g hg.1 hc }
  apply FL.group_of_posStreams TL (leviSub_irred hm h) (leviSub_closed hG.1 _)
    hTL (torus_irred TL) (torus_closed_sub hG.1) le_rfl
  intro a ha ho
  exfalso
  obtain ⟨Y, hYL, hYn, hYw⟩ := ho
  have hYG : Y ∈ FL.tangent G := by
    obtain ⟨g, hgL, hgv⟩ := (mem_tangent_iff L Y).mp hYL
    refine (mem_tangent_iff G Y).mpr ⟨g, ?_, hgv⟩
    intro p hp
    exact hgL p fun x => hp ⟨x.val, x.property.1⟩
  have hYb : LiuWeyl.WG.block (degree w h) Y := by
    intro i j hij
    have h0 := (PinLines.tangent_bridge L Y).mpr hYL (X (true, i, j)) fun x hx => by
      simpa [Orbit4.point] using hx.2 i j hij
    simpa [Orbit4.jet, Orbit4.base, Orbit4.dir, Matrix.one_apply] using h0
  have hYwt : ∀ i j, Y i j ≠ 0 → w i - w j = a :=
    (PinMatrix.weight_iff T.t ht a Y).mpr hYw
  have hex : ∃ i j : Fin n, Y i j ≠ 0 := by
    by_contra! hall
    exact hYn (Matrix.ext fun i j => hall i j)
  obtain ⟨i, j, hij⟩ := hex
  have hne : i ≠ j := by
    intro he; subst he
    apply ha
    rw [← hYwt i i hij, sub_self]
  have hpin : TcV.pin G w a Y := (PinLines.pin_iff ht).mpr ⟨hYn, hYG, hYw⟩
  have hlie : WG.lie (TcV.pts G) Y := RPar.Roots.pinLie hpin
  obtain ⟨c, hc⟩ := RPar.Roots.witness hm hlie hne hij
  have hdeg : degree w h i = degree w h j := by
    by_contra hd; exact hij (hYb i j hd)
  apply hr (w i - w j, c) hc
  rw [pair_sub]
  exact sub_eq_zero.mpr hdeg

lemma std_borel_solvable (hm : Shape G w D) (hr : Reg D h)
    {T : TorusChart r G} (ht : ∀ t, (T.t t).val = TcV.T w t) :
    Group.IsSolvable (parabSub G (degree w h)) := by
  let e := degree w h
  let perm : Equiv.Perm (Fin n) := Tuple.sort fun i => -e i
  have hmono : ∀ i j : Fin n, i ≤ j → e (perm j) ≤ e (perm i) := fun i j hij => by
    have h1 : -e (perm i) ≤ -e (perm j) := Tuple.monotone_sort (fun i => -e i) hij
    omega
  let F : ℕ → Submodule B (Fin n → B) := fun k =>
    Submodule.span B {v | ∃ j : Fin n, j.val < k ∧ v = Pi.single (perm j) 1}
  have hFm : Monotone F := fun i j hij => Submodule.span_mono fun v ⟨t, ht, hv⟩ =>
    ⟨t, lt_of_lt_of_le ht hij, hv⟩
  have hFd : ∀ k ≤ n, Module.finrank B (F k) = k := by
    intro k hk
    let s : Finset (Fin n) := Finset.univ.filter fun j : Fin n => j.val < k
    have hcard : s.card = k := by
      let eqv : Fin k ≃ ↥s :=
        { toFun := fun i => ⟨⟨i.val, lt_of_lt_of_le i.isLt hk⟩, by simp [s]⟩
          invFun := fun j => ⟨j.val.val, (Finset.mem_filter.mp j.property).2⟩
          left_inv := fun i => rfl
          right_inv := fun j => rfl }
      rw [← Fintype.card_coe, ← Fintype.card_congr eqv, Fintype.card_fin]
    have hset : {v : Fin n → B | ∃ j : Fin n, j.val < k ∧ v = Pi.single (perm j) 1} =
        Set.range (fun j : ↥s => (Pi.single (perm j.val) (1 : B) : Fin n → B)) := by
      ext v; constructor
      · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j, by simp [s, hj]⟩, rfl⟩
      · rintro ⟨j, rfl⟩; exact ⟨j.val, (Finset.mem_filter.mp j.property).2, rfl⟩
    have hli : LinearIndependent B (fun j : ↥s => (Pi.single (perm j.val) (1 : B) : Fin n → B)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc j
      have := congrFun hc (perm j.val)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      rw [Finset.sum_eq_single j] at this
      · simpa using this
      · intro l _ hne
        have hne' : perm j.val ≠ perm l.val := fun he => hne (Subtype.ext (perm.injective he.symm))
        simp [Pi.single_eq_of_ne hne']
      · intro h; exact absurd (Finset.mem_univ j) h
    change Module.finrank B (Submodule.span B _) = k
    rw [hset, finrank_span_eq_card hli, Fintype.card_coe, hcard]
  have hFs : ∀ g ∈ parabSub G e, ∀ k, ∀ v ∈ F k, Matrix.toLin' g.val v ∈ F k := by
    intro g hg k v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨j, hj, rfl⟩
      have hvec : Matrix.toLin' g.val (Pi.single (perm j) 1) =
          ∑ i : Fin n, g.val (perm i) (perm j) • Pi.single (perm i) 1 := by
        ext t
        obtain ⟨i0, rfl⟩ := perm.surjective t
        simp [Matrix.toLin'_apply, Finset.sum_apply, Pi.single_apply,
          perm.injective.eq_iff]
      rw [hvec]
      refine Submodule.sum_mem _ fun i _ => ?_
      by_cases hi : i.val < k
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
      · have hle : e (perm i) ≤ e (perm j) := hmono j i (by omega)
        have h0 : g.val (perm i) (perm j) = 0 := by
          rcases lt_or_eq_of_le hle with hlt | heq
          · exact hg.2 (perm i) (perm j) hlt
          · obtain ⟨l, hl, hlv, _⟩ := blockMat_mem_G (hm.co h) (shape_geom hm).1 hg
            have hlT : l ∈ T.t.range := by
              rw [← std_levi_eq_torus hm hr ht]; exact hl
            obtain ⟨t, rfl⟩ := hlT
            have hne : perm i ≠ perm j := fun eq => hi ((perm.injective eq) ▸ hj)
            have := congrArg (fun M : Matrix (Fin n) (Fin n) B => M (perm i) (perm j)) hlv
            rw [ht t, TcV.T, Matrix.diagonal_apply_ne _ hne] at this
            simp only [blockMat, Matrix.of_apply] at this
            rw [if_pos heq] at this
            exact this.symm
        simp [h0]
    · simp
    · intro x y _ _ hx hy; rw [map_add]; exact add_mem hx hy
    · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ c hx
  exact FL.flag_solvable (parabSub G e) F hFm hFd hFs

lemma std_borel_isBorel (hm : Shape G w D) (hr : Reg D h)
    {T : TorusChart r G} (ht : ∀ t, (T.t t).val = TcV.T w t) :
    IsBorelOf (parabSub G (degree w h)) G := by
  let B0 := parabSub G (degree w h)
  have hG := shape_geom hm
  have hTB : T.t.range ≤ B0 := by
    rintro _ ⟨t, rfl⟩
    refine ⟨T.inside ⟨t, rfl⟩, fun i j hij => ?_⟩
    rw [ht t, TcV.T, Matrix.diagonal_apply_ne _ (fun he => hij.ne (congrArg _ he))]
  refine ⟨fun _ hx => hx.1, parabSub_closed hG.1 _, parabSub_irred hm h,
    std_borel_solvable hm hr ht, ?_⟩
  intro C hBC hCG hCc hCi hCs
  refine le_antisymm ?_ hBC
  have hrank := WG.rank_one_of_reductive (TcV.gd G) hm.irr hm.closed (RPar.Roots.red hm)
    (RPar.Roots.torparam hm) (RPar.Roots.maxt hm)
  have hbru := WG.bruhat (TcV.gd G) hm.irr hm.closed (RPar.Roots.torparam hm)
    (RPar.Roots.maxt hm) hrank (degree w h) (hm.co h)
  intro x hxC
  obtain ⟨p, q, z, hp, hq, hp', hq', hz, he⟩ := hbru x.val ⟨x, hCG hxC, rfl⟩
  obtain ⟨gp, hgp, rfl⟩ := hp
  obtain ⟨gq, hgq, rfl⟩ := hq
  obtain ⟨gz, hgz, rfl⟩ := hz.1
  have gpB : gp ∈ B0 := ⟨hgp, (high_iff _ _).mp hp'⟩
  have gqB : gq ∈ B0 := ⟨hgq, (high_iff _ _).mp hq'⟩
  have gzC : gz ∈ C := by
    have heq : gz = gp⁻¹ * x * gq⁻¹ := Units.ext (by
      change gz.val = gp.inv * x.val * gq.inv
      rw [show gp.inv = gp.val⁻¹ from (TcV.un_inv gp).symm,
          show gq.inv = gq.val⁻¹ from (TcV.un_inv gq).symm, he]
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_right _ _ ((Matrix.isUnit_iff_isUnit_det _).mp gq.isUnit),
          Matrix.nonsing_inv_mul_cancel_left _ _ ((Matrix.isUnit_iff_isUnit_det _).mp gp.isUnit)])
    rw [heq]
    exact C.mul_mem (C.mul_mem (C.inv_mem (hBC gpB)) hxC) (C.inv_mem (hBC gqB))
  have gzN : gz ∈ normGrp T := by
    refine ⟨hgz, ?_⟩
    change gz ∈ Subgroup.normalizer (T.t.range : Set (Matrix (Fin n) (Fin n) B)ˣ)
    rw [Subgroup.mem_normalizer_iff]
    intro u
    constructor
    · rintro ⟨t, rfl⟩
      have hmem : gz.val * (T.t t).val * gz.val⁻¹ ∈ TcV.pts G ∧ WY.diag (gz.val * (T.t t).val * gz.val⁻¹) :=
        hz.2.1 (T.t t).val ⟨⟨T.t t, T.inside ⟨t, rfl⟩, rfl⟩, by
          rw [ht t]; exact fun i j hij => Matrix.diagonal_apply_ne _ hij⟩
      obtain ⟨s, hs⟩ := RPar.Roots.torus hm _ hmem
      refine ⟨s, Units.ext ?_⟩
      change (T.t s).val = gz.val * (T.t t).val * gz.inv
      rw [show gz.inv = gz.val⁻¹ from (TcV.un_inv gz).symm, ht s, hs]
    · rintro ⟨t, ht'⟩
      have hmem : gz.val⁻¹ * (gz * u * gz⁻¹).val * gz.val ∈ TcV.pts G ∧
          WY.diag (gz.val⁻¹ * (gz * u * gz⁻¹).val * gz.val) :=
        hz.2.2 (gz * u * gz⁻¹).val ⟨⟨T.t t, T.inside ⟨t, rfl⟩, congrArg Units.val ht'⟩, by
          rw [← ht', ht t]; exact fun i j hij => Matrix.diagonal_apply_ne _ hij⟩
      have hu_eq : gz.val⁻¹ * (gz * u * gz⁻¹).val * gz.val = u.val := by
        change gz.val⁻¹ * (gz.val * u.val * gz.inv) * gz.val = u.val
        rw [show gz.inv = gz.val⁻¹ from (TcV.un_inv gz).symm,
          Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul _
            ((Matrix.isUnit_iff_isUnit_det _).mp gz.isUnit), Matrix.mul_one,
          Matrix.nonsing_inv_mul_cancel_left _ _ ((Matrix.isUnit_iff_isUnit_det _).mp gz.isUnit)]
      rw [hu_eq] at hmem
      obtain ⟨s, hs⟩ := RPar.Roots.torus hm _ hmem
      exact ⟨s, Units.ext ((ht s).trans hs.symm)⟩
  have gzT : gz ∈ T.t.range :=
    FL.normalizer_of_solvable T (hTB.trans hBC) hCG hCi hCs gzC gzN
  have hx_eq : x = gp * gz * gq := Units.ext he
  rw [hx_eq]
  exact B0.mul_mem (B0.mul_mem gpB (hTB gzT)) gqB

lemma borel_conj_std (hm : Shape G w D) (hr : Reg D h)
    {T : TorusChart r G} (ht : ∀ t, (T.t t).val = TcV.T w t)
    {D0 : Subgroup (Matrix (Fin n) (Fin n) B)ˣ} (hD0 : IsBorelOf D0 G) :
    ∃ g ∈ G, D0 = (parabSub G (degree w h)).map (MulAut.conj g).toMonoidHom := by
  let B0 := parabSub G (degree w h)
  have hG := shape_geom hm
  have hB0 := std_borel_isBorel hm hr ht
  have hTB : T.t.range ≤ B0 := by
    rintro _ ⟨t, rfl⟩
    refine ⟨T.inside ⟨t, rfl⟩, fun i j hij => ?_⟩
    rw [ht t, TcV.T, Matrix.diagonal_apply_ne _ (fun he => hij.ne (congrArg _ he))]
  let _ : Module.Finite B (FP B n) := FL.fp_finite B n
  obtain ⟨ρ, U, v, hO, _⟩ := FL.full_flags hG hB0 T hTB
  obtain ⟨y, hyU, hy0, hDy⟩ :=
    FL.borel_point ρ hD0 hO.regular U hO.closed ⟨v, hO.base, hO.nonzero⟩ hO.stable
  obtain ⟨g, a, ha0, hya⟩ := hO.transitive y hyU hy0
  have hDpart : PI.SS.partGroup (LineStab ρ y) = D0 :=
    FL.borel_is_part ρ hG.1 hD0 hO.regular hy0 (hO.solvable y hyU hy0) hDy
  have hstab_eq : LineStab ρ y = (LineStab ρ v).map (MulAut.conj g.val).toMonoidHom := by
    ext x; constructor
    · intro hx
      refine ⟨g.val⁻¹ * x * g.val, ?_, by change g.val * (g.val⁻¹ * x * g.val) * g.val⁻¹ = x; group⟩
      have hxG : x ∈ G := LineStab_le ρ y hx
      let xG : G := ⟨x, hxG⟩
      obtain ⟨c, hc⟩ := (mem_lineStab ρ y xG).mp hx
      refine (mem_lineStab ρ v (g⁻¹ * xG * g)).mpr ⟨c, ?_⟩
      have h1 : ρ xG (ρ g v) = c • ρ g v := by
        have := hc
        rw [hya, map_smul] at this
        exact smul_right_injective _ ha0 (by simpa [smul_comm a c] using this)
      calc ρ (g⁻¹ * xG * g) v
        = ρ g⁻¹ (ρ xG (ρ g v)) := by simp [map_mul, mul_apply_eq_comp]
        _ = ρ g⁻¹ (c • ρ g v) := by rw [h1]
        _ = c • ρ (g⁻¹ * g) v := by rw [map_smul, map_mul, mul_apply_eq_comp]
        _ = c • v := by simp
    · rintro ⟨z, hz, rfl⟩
      have hzG : z ∈ G := LineStab_le ρ v hz
      let zG : G := ⟨z, hzG⟩
      obtain ⟨c, hc⟩ := (mem_lineStab ρ v zG).mp hz
      refine (mem_lineStab ρ y (g * zG * g⁻¹)).mpr ⟨c, ?_⟩
      rw [hya, map_smul]
      calc a • ρ (g * zG * g⁻¹) (ρ g v)
        = a • ρ g (ρ zG (ρ (g⁻¹ * g) v)) := by simp [map_mul, mul_apply_eq_comp]
        _ = a • ρ g (c • v) := by simp [hc]
        _ = c • (a • ρ g v) := by rw [map_smul, smul_comm]
  have hpart_conj : PI.SS.partGroup ((LineStab ρ v).map (MulAut.conj g.val).toMonoidHom) =
      (PI.SS.partGroup (LineStab ρ v)).map (MulAut.conj g.val).toMonoidHom := by
    ext x; constructor
    · rintro ⟨S, hSi, hSsub, h1, hxS⟩
      refine ⟨g.val⁻¹ * x * g.val,
        ⟨(fun y => g.val⁻¹ * y * g.val) '' S, PI.SS.irr_translate hSi g.val⁻¹ g.val, ?_,
          ⟨1, h1, by simp⟩, ⟨x, hxS, rfl⟩⟩,
        by change g.val * (g.val⁻¹ * x * g.val) * g.val⁻¹ = x; group⟩
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨z, hz, hze⟩ := hSsub hu
      have : g.val⁻¹ * u * g.val = z := by
        rw [← hze]; change g.val⁻¹ * (g.val * z * g.val⁻¹) * g.val = z; group
      change g.val⁻¹ * u * g.val ∈ LineStab ρ v
      rw [this]; exact hz
    · rintro ⟨z, ⟨S, hSi, hSsub, h1, hzS⟩, rfl⟩
      refine ⟨(fun y => g.val * y * g.val⁻¹) '' S, PI.SS.irr_translate hSi g.val g.val⁻¹, ?_,
        ⟨1, h1, by simp⟩, ⟨z, hzS, rfl⟩⟩
      rintro _ ⟨u, hu, rfl⟩
      exact ⟨u, hSsub hu, rfl⟩
  refine ⟨g.val, g.property, ?_⟩
  rw [← hDpart, hstab_eq, hpart_conj, hO.borel]

end BorelAndParabolic

section SimpleRootsAndParabolic
variable {n r : ℕ} {B : Type} [Field B] [IsAlgClosed B]
variable {G : Subgroup (Matrix (Fin n) (Fin n) B)ˣ}
variable {w : Fin n → TcV.X r} {D : Finset (TcV.X r × TcV.X r)} {h : TcV.X r}

/-- Reflection on the character lattice X r induced by a root-coroot pair d. -/
def refX (d : TcV.X r × TcV.X r) (x : TcV.X r) : TcV.X r :=
  x - TcV.pair x d.2 • d.1

def refX_linear (d : TcV.X r × TcV.X r) : TcV.X r →ₗ[ℤ] TcV.X r where
  toFun := refX d
  map_add' x y := by funext i; simp only [refX, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pair_add_l]; ring
  map_smul' c x := by funext i; simp only [refX, RingHom.id_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pair_smul_l]; ring

lemma refX_invol {d : TcV.X r × TcV.X r} (h2 : TcV.pair d.1 d.2 = 2) (x : TcV.X r) :
    refX d (refX d x) = x := by
  unfold refX
  rw [pair_sub_l, pair_smul_l, h2]
  funext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Cocharacter-side Weyl-invariant positive definite inner product on ℝ^r. -/
noncomputable def coIP (hm : Shape G w D) (u v : Fin r → ℝ) : ℝ :=
  letI : Finite ↥(WY.WG (TcV.gd G)) := wg_finite (TcV.gd G)
  letI : Fintype ↥(WY.WG (TcV.gd G)) := Fintype.ofFinite _
  ∑ σ : ↥(WY.WG (TcV.gd G)), ∑ i : Fin n,
    (∑ j : Fin r, ((WY.act σ ⟨degree w (Pi.single j 1), hm.co _⟩).val i : ℝ) * u j) *
    (∑ j : Fin r, ((WY.act σ ⟨degree w (Pi.single j 1), hm.co _⟩).val i : ℝ) * v j)

private lemma coIP_int (hm : Shape G w D) (x y : TcV.X r) :
    letI : Finite ↥(WY.WG (TcV.gd G)) := wg_finite (TcV.gd G)
    letI : Fintype ↥(WY.WG (TcV.gd G)) := Fintype.ofFinite _
    coIP hm (fun j => (x j : ℝ)) (fun j => (y j : ℝ)) =
    ∑ σ : ↥(WY.WG (TcV.gd G)), ∑ i : Fin n,
      ((WY.act σ ⟨degree w x, hm.co x⟩).val i : ℝ) *
      ((WY.act σ ⟨degree w y, hm.co y⟩).val i : ℝ) := by
  have hact_eq (σ : ↥(WY.WG (TcV.gd G))) (z : TcV.X r) (i : Fin n) :
      ((WY.act σ ⟨degree w z, hm.co z⟩).val i : ℝ) =
      ∑ j : Fin r, ((WY.act σ ⟨degree w (Pi.single j 1), hm.co _⟩).val i : ℝ) * (z j : ℝ) := by
    change ((degree w z (WY.coord σ i) : ℤ) : ℝ) =
      ∑ j : Fin r, ((degree w (Pi.single j 1) (WY.coord σ i) : ℤ) : ℝ) * (z j : ℝ)
    simp only [degree, TcV.pair, Int.cast_sum, Int.cast_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [Finset.sum_eq_single j]
    · simp
    · intro m _ hmj; simp [Pi.single_eq_of_ne hmj]
    · intro h; exact absurd (Finset.mem_univ j) h
  unfold coIP
  exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun i _ => by
    rw [← hact_eq σ x i, ← hact_eq σ y i]

private lemma coIP_comm (hm : Shape G w D) (u v : Fin r → ℝ) : coIP hm u v = coIP hm v u := by
  unfold coIP
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

private lemma coIP_nonneg (hm : Shape G w D) (u : Fin r → ℝ) : 0 ≤ coIP hm u u := by
  unfold coIP
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private lemma coIP_pos (hm : Shape G w D) {u : Fin r → ℝ} (hu : u ≠ 0) : 0 < coIP hm u u := by
  letI : Finite ↥(WY.WG (TcV.gd G)) := wg_finite (TcV.gd G)
  letI : Fintype ↥(WY.WG (TcV.gd G)) := Fintype.ofFinite _
  refine lt_of_le_of_ne (coIP_nonneg hm u) fun h0 => hu ?_
  have hs1 := (Finset.sum_eq_zero_iff_of_nonneg (fun σ _ =>
    Finset.sum_nonneg fun i _ => mul_self_nonneg _)).mp h0.symm 1 (Finset.mem_univ 1)
  have hs2 (i : Fin n) : ∑ j : Fin r, (degree w (Pi.single j 1) i : ℝ) * u j = 0 := by
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _).mp hs1 i (Finset.mem_univ i)
    have hact1 (j : Fin r) :
        (WY.act (1 : ↥(WY.WG (TcV.gd G))) ⟨degree w (Pi.single j 1), hm.co _⟩).val i =
        degree w (Pi.single j 1) i :=
      congrFun (congrArg Subtype.val (WY.act_one (⟨degree w (Pi.single j 1), hm.co _⟩ : WY.Co (TcV.pts G)))) i
    simpa [hact1] using mul_self_eq_zero.mp this
  funext m
  choose e he using fun j => hm.2.2.2.1.sum (Pi.single j 1)
  have hsum := Finset.sum_eq_zero (s := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
    show (e m i : ℝ) * ∑ j : Fin r, (degree w (Pi.single j 1) i : ℝ) * u j = 0 by
      rw [hs2 i, mul_zero]
  simp only [mul_zero, Finset.mul_sum] at hsum
  rw [Finset.sum_comm] at hsum
  have hcoeff (j : Fin r) :
      ∑ i : Fin n, (e m i : ℝ) * (degree w (Pi.single j 1) i : ℝ) = if j = m then 1 else 0 := by
    have hZ : ∑ i : Fin n, e m i * w i j = (Pi.single m (1 : ℤ) : TcV.X r) j := by
      simpa [TcV.each] using (congrFun (he m) j).symm
    have hd_eq (i : Fin n) : degree w (Pi.single j 1) i = w i j := by
      simp [degree, TcV.pair, Pi.single_apply]
    simp_rw [hd_eq]
    have hR : ∑ i : Fin n, (e m i : ℝ) * (w i j : ℝ) = (((Pi.single m (1 : ℤ) : TcV.X r) j) : ℝ) := by
      exact_mod_cast hZ
    rw [hR, Pi.single_apply]
    by_cases hjm : j = m
    · subst hjm; simp
    · simp [hjm, Ne.symm hjm]
  calc u m = ∑ j : Fin r, (if j = m then (1 : ℝ) else 0) * u j := by simp
    _ = ∑ j : Fin r, ∑ i : Fin n, (e m i : ℝ) * ((degree w (Pi.single j 1) i : ℝ) * u j) :=
          Finset.sum_congr rfl fun j _ => by
            rw [← hcoeff j, Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ => by ring
    _ = 0 := hsum

private lemma coIP_refCo (hm : Shape G w D) {d : TcV.X r × TcV.X r} (hd : d ∈ D)
    (u v : Fin r → ℝ) :
    let refCoR : (Fin r → ℝ) → (Fin r → ℝ) :=
      fun x j => x j - (∑ m : Fin r, (d.1 m : ℝ) * x m) * (d.2 j : ℝ)
    coIP hm (refCoR u) (refCoR v) = coIP hm u v := by
  intro refCoR
  letI : Finite ↥(WY.WG (TcV.gd G)) := wg_finite (TcV.gd G)
  letI : Fintype ↥(WY.WG (TcV.gd G)) := Fintype.ofFinite _
  obtain ⟨_, h2d, g, hg, hconj⟩ := (hm.2.2.2.2.2.2 d.1 d.2).mp hd
  have hgn : WY.normal (TcV.pts G) g.val := by
    refine ⟨⟨g, hg, rfl⟩, ?_, ?_⟩
    · rintro _ ⟨⟨u0, hu0, rfl⟩, hdu⟩
      obtain ⟨t, ht'⟩ := RPar.Roots.torus hm _ ⟨⟨u0, hu0, rfl⟩, hdu⟩
      have he : g.val * u0.val * g.val⁻¹ = TcV.T w (fun i => t i / TcV.ev t d.1 ^ d.2 i) := by
        rw [ht', TcV.un_inv g]; exact hconj t
      rw [he]
      exact ⟨⟨_, (hm.2.2.2.2.1 _).choose_spec.1, (hm.2.2.2.2.1 _).choose_spec.2⟩,
        fun i j hij => Matrix.diagonal_apply_ne _ hij⟩
    · rintro _ ⟨⟨u0, hu0, rfl⟩, hdu⟩
      obtain ⟨t, ht'⟩ := RPar.Roots.torus hm _ ⟨⟨u0, hu0, rfl⟩, hdu⟩
      let s := fun i => t i / TcV.ev t d.1 ^ d.2 i
      have hss : ∀ i, s i / TcV.ev s d.1 ^ d.2 i = t i := by
        intro i
        have hev : TcV.ev s d.1 = (TcV.ev t d.1)⁻¹ := by
          change ∏ j, (t j / TcV.ev t d.1 ^ d.2 j) ^ d.1 j = _
          simp only [div_zpow, Finset.prod_div_distrib, ← zpow_mul (TcV.ev t d.1)]
          rw [prod_zpow_sum, show ∑ j, d.2 j * d.1 j = TcV.pair d.1 d.2 by
            simp [TcV.pair, mul_comm], h2d]
          change TcV.ev t d.1 / TcV.ev t d.1 ^ (2 : ℤ) = _
          rw [show (2 : ℤ) = 1 + 1 by norm_num, zpow_add (TcV.ev t d.1), zpow_one,
            div_mul_eq_div_div, div_self', one_div]
        simp only [s, hev, inv_zpow (TcV.ev t d.1), div_inv_eq_mul, div_mul_cancel]
      have he : g.val * TcV.T w s * g.val⁻¹ = u0.val := by
        rw [ht', TcV.un_inv g, hconj s]; congr 1; funext i; exact hss i
      have he' : g.val⁻¹ * u0.val * g.val = TcV.T w s := by
        rw [← he]; simp only [Matrix.mul_assoc]
        rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit),
          Matrix.mul_one,
          Matrix.nonsing_inv_mul_cancel_left _ _ ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit)]
      rw [he']
      exact ⟨⟨_, (hm.2.2.2.2.1 _).choose_spec.1, (hm.2.2.2.2.1 _).choose_spec.2⟩,
        fun i j hij => Matrix.diagonal_apply_ne _ hij⟩
  let σd : ↥(WY.WG (TcV.gd G)) := ⟨WY.onT (TcV.gd G) ⟨g.val, hgn⟩, ⟨⟨g.val, hgn⟩, rfl⟩⟩
  have hact_co (z : TcV.X r) :
      WY.act σd ⟨degree w z, hm.co z⟩ =
        ⟨degree w (z - TcV.pair z d.1 • d.2), hm.co (z - TcV.pair z d.1 • d.2)⟩ := by
    apply Subtype.ext; funext i
    have hdeg (c : Bˣ) :
        c ^ (WY.act σd ⟨degree w z, hm.co z⟩).val i = c ^ degree w (z - TcV.pair z d.1 • d.2) i := by
      have hc := WY.coord_pt σd ⟨degree w z, hm.co z⟩ c
      have had : g.val * TcV.T w (fun m => c ^ z m) * g.inv =
          WY.pt (fun j => (⟨degree w z, hm.co z⟩ : WY.Co (TcV.pts G)).val (WY.coord σd j)) c := by
        rw [RPar.Roots.Tpow w c z, ← TcV.un_inv g]; exact hc
      rw [hconj] at had
      have h1 : TcV.ev (fun m => c ^ z m) d.1 = c ^ TcV.pair z d.1 := by
        unfold TcV.ev TcV.pair
        rw [← prod_zpow_sum]
        exact Finset.prod_congr rfl fun m _ => (zpow_mul c (z m) (d.1 m)).symm
      have hev : TcV.ev (fun j => c ^ z j / TcV.ev (fun m => c ^ z m) d.1 ^ d.2 j) (w i) =
          c ^ degree w (z - TcV.pair z d.1 • d.2) i := by
        unfold TcV.ev
        simp only [div_zpow, Finset.prod_div_distrib]
        have hnum : ∏ x : Fin r, (c ^ z x) ^ w i x = c ^ ∑ x : Fin r, z x * w i x := by
          rw [← prod_zpow_sum]
          exact Finset.prod_congr rfl fun x _ => (zpow_mul c (z x) (w i x)).symm
        have hden : ∏ x : Fin r, ((∏ m : Fin r, (c ^ z m) ^ d.1 m) ^ d.2 x) ^ w i x =
            c ^ ∑ x : Fin r, TcV.pair z d.1 * (d.2 x * w i x) := by
          rw [← prod_zpow_sum]
          exact Finset.prod_congr rfl fun x _ => by
            rw [show ∏ m : Fin r, (c ^ z m) ^ d.1 m = c ^ TcV.pair z d.1 from h1,
              ← zpow_mul c, ← zpow_mul c, mul_assoc]
        rw [hnum, hden, div_eq_mul_inv, ← zpow_neg c, ← zpow_add c, ← sub_eq_add_neg]
        congr 1
        simp only [degree, TcV.pair, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
          Finset.sum_sub_distrib]
        congr 1
        · exact Finset.sum_congr rfl fun j _ => mul_comm _ _
        · exact Finset.sum_congr rfl fun j _ => by ring
      have hdiag := congrArg (fun M : Matrix (Fin n) (Fin n) B => M i i) had
      simp only [TcV.T, WY.pt, Matrix.diagonal_apply_eq] at hdiag
      rw [hev] at hdiag
      exact Units.ext hdiag.symm
    exact zpow_unique hdeg
  have hcoord_lin (σ : ↥(WY.WG (TcV.gd G))) (i : Fin n) (x : Fin r → ℝ) :
      ∑ j : Fin r, ((WY.act σ ⟨degree w (Pi.single j 1), hm.co _⟩).val i : ℝ) * refCoR x j =
      ∑ j : Fin r, ((WY.act (σ * σd) ⟨degree w (Pi.single j 1), hm.co _⟩).val i : ℝ) * x j := by
    have hbasis (j : Fin r) :
        ((WY.act (σ * σd) ⟨degree w (Pi.single j 1), hm.co _⟩).val i : ℝ) =
        ∑ k : Fin r, ((WY.act σ ⟨degree w (Pi.single k 1), hm.co _⟩).val i : ℝ) *
          (refCoR (fun m => (((Pi.single j (1 : ℤ) : TcV.X r) m : ℤ) : ℝ)) k) := by
      rw [WY.act_mul, hact_co (Pi.single j 1)]
      change ((degree w (Pi.single j 1 - TcV.pair (Pi.single j 1) d.1 • d.2) (WY.coord σ i) : ℤ) : ℝ) = _
      have hr_eq (k : Fin r) :
          refCoR (fun m => (((Pi.single j (1 : ℤ) : TcV.X r) m : ℤ) : ℝ)) k =
          (((Pi.single j 1 - TcV.pair (Pi.single j 1) d.1 • d.2 : TcV.X r) k : ℤ) : ℝ) := by
        simp only [refCoR, TcV.pair, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub,
          Int.cast_mul, Int.cast_sum]
        congr 2; exact Finset.sum_congr rfl fun m _ => mul_comm _ _
      simp_rw [hr_eq]
      simp only [degree, TcV.pair, Int.cast_sum, Int.cast_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      change ((w (WY.coord σ i) k : ℤ) : ℝ) * _ =
        ((∑ m : Fin r, w (WY.coord σ i) m * (Pi.single k (1 : ℤ) : TcV.X r) m : ℤ) : ℝ) * _
      congr 1
      apply congrArg (Int.cast (R := ℝ))
      rw [Finset.sum_eq_single k]
      · simp
      · intro m _ hmk; simp [Pi.single_eq_of_ne hmk]
      · intro h; exact absurd (Finset.mem_univ k) h
    simp_rw [hbasis, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hfac : ∑ j : Fin r,
        ((WY.act σ ⟨degree w (Pi.single k 1), hm.co _⟩).val i : ℝ) *
          refCoR (fun m => (((Pi.single j (1 : ℤ) : TcV.X r) m : ℤ) : ℝ)) k * x j =
        ((WY.act σ ⟨degree w (Pi.single k 1), hm.co _⟩).val i : ℝ) *
          ∑ j : Fin r, refCoR (fun m => (((Pi.single j (1 : ℤ) : TcV.X r) m : ℤ) : ℝ)) k * x j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [hfac]
    congr 1
    have hsplit : ∑ j : Fin r, refCoR (fun m => (((Pi.single j (1 : ℤ) : TcV.X r) m : ℤ) : ℝ)) k * x j =
        (∑ j : Fin r, (((Pi.single j (1 : ℤ) : TcV.X r) k : ℤ) : ℝ) * x j) -
        ∑ j : Fin r, (∑ m : Fin r, (d.1 m : ℝ) * (((Pi.single j (1 : ℤ) : TcV.X r) m : ℤ) : ℝ)) * (d.2 k : ℝ) * x j := by
      simp only [refCoR, sub_mul, Finset.sum_sub_distrib]
    rw [hsplit]
    simp only [refCoR]
    congr 1
    · rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [Pi.single_eq_of_ne (Ne.symm hjk)]
      · intro h; exact absurd (Finset.mem_univ k) h
    · have hinner (j : Fin r) :
          ∑ m : Fin r, (d.1 m : ℝ) * (((Pi.single j (1 : ℤ) : TcV.X r) m : ℤ) : ℝ) = (d.1 j : ℝ) := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro m _ hmj; simp [Pi.single_eq_of_ne hmj]
        · intro h; exact absurd (Finset.mem_univ j) h
      simp_rw [hinner]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
  unfold coIP
  simp_rw [hcoord_lin]
  exact Fintype.sum_equiv (Equiv.mulRight σd) _ _ fun _ => rfl

/-- Gram matrix of coIP in the standard basis of ℝ^r. -/
noncomputable def gramM (hm : Shape G w D) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun j k => coIP hm (Pi.single j 1) (Pi.single k 1)

private lemma gramM_quad (hm : Shape G w D) (u v : Fin r → ℝ) :
    dotProduct u ((gramM hm).mulVec v) = coIP hm u v := by
  letI : Finite ↥(WY.WG (TcV.gd G)) := wg_finite (TcV.gd G)
  letI : Fintype ↥(WY.WG (TcV.gd G)) := Fintype.ofFinite _
  have hsingle (j : Fin r) (σ : ↥(WY.WG (TcV.gd G))) (i : Fin n) :
      ∑ m : Fin r, ((WY.act σ ⟨degree w (Pi.single m 1), hm.co _⟩).val i : ℝ) *
        (Pi.single j (1 : ℝ) : Fin r → ℝ) m =
      ((WY.act σ ⟨degree w (Pi.single j 1), hm.co _⟩).val i : ℝ) := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro m _ hmj; simp [Pi.single_eq_of_ne hmj]
    · intro h; exact absurd (Finset.mem_univ j) h
  simp only [dotProduct, Matrix.mulVec, gramM, Matrix.of_apply, coIP, hsingle,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hstep (k : Fin r) :
      (∑ j : Fin r, ∑ σ : ↥(WY.WG (TcV.gd G)), ∑ i : Fin n,
        u j * (((WY.act σ ⟨degree w (Pi.single j 1), hm.co _⟩).val i : ℝ) *
          ((WY.act σ ⟨degree w (Pi.single k 1), hm.co _⟩).val i : ℝ) * v k)) =
      ∑ σ : ↥(WY.WG (TcV.gd G)), ∑ i : Fin n, ∑ j : Fin r,
        u j * (((WY.act σ ⟨degree w (Pi.single j 1), hm.co _⟩).val i : ℝ) *
          ((WY.act σ ⟨degree w (Pi.single k 1), hm.co _⟩).val i : ℝ) * v k) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun σ _ => Finset.sum_comm
  simp_rw [hstep]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring

private lemma gramM_symm (hm : Shape G w D) : (gramM hm)ᵀ = gramM hm := by
  ext j k; exact coIP_comm hm _ _

private lemma gramM_det_unit (hm : Shape G w D) : IsUnit (gramM hm).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have hpos := coIP_pos hm hv0
  rw [← gramM_quad hm v v, hv, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Finite Weyl-invariant positive definite inner product on ℝ^r (dual to coIP). -/
noncomputable def weylIP_R (hm : Shape G w D) (u v : Fin r → ℝ) : ℝ :=
  dotProduct u ((gramM hm)⁻¹.mulVec v)

/-- Finite Weyl-invariant positive definite inner product on X r (valued in ℝ). -/
noncomputable def weylIP (hm : Shape G w D) (x y : TcV.X r) : ℝ :=
  weylIP_R hm (fun j => (x j : ℝ)) (fun j => (y j : ℝ))

lemma weylIP_R_comm (hm : Shape G w D) (u v : Fin r → ℝ) :
    weylIP_R hm u v = weylIP_R hm v u := by
  unfold weylIP_R
  have hsym : ((gramM hm)⁻¹)ᵀ = (gramM hm)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, gramM_symm]
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym]

lemma weylIP_R_add_left (hm : Shape G w D) (u1 u2 v : Fin r → ℝ) :
    weylIP_R hm (u1 + u2) v = weylIP_R hm u1 v + weylIP_R hm u2 v := by
  unfold weylIP_R; exact add_dotProduct _ _ _

lemma weylIP_R_smul_left (hm : Shape G w D) (c : ℝ) (u v : Fin r → ℝ) :
    weylIP_R hm (c • u) v = c * weylIP_R hm u v := by
  unfold weylIP_R; exact smul_dotProduct _ _ _

lemma weylIP_R_nonneg (hm : Shape G w D) (u : Fin r → ℝ) : 0 ≤ weylIP_R hm u u := by
  let z := (gramM hm)⁻¹.mulVec u
  have heq : weylIP_R hm u u = coIP hm z z := by
    rw [← gramM_quad hm z z]
    unfold weylIP_R
    have hmul : (gramM hm).mulVec z = u := by
      simp [z, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (gramM_det_unit hm)]
    rw [hmul, dotProduct_comm]
  rw [heq]; exact coIP_nonneg hm z

lemma weylIP_R_pos (hm : Shape G w D) {u : Fin r → ℝ} (hu : u ≠ 0) : 0 < weylIP_R hm u u := by
  let z := (gramM hm)⁻¹.mulVec u
  have hz0 : z ≠ 0 := fun h => hu (by
    have := congrArg (gramM hm).mulVec h
    simpa [z, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (gramM_det_unit hm)] using this)
  have heq : weylIP_R hm u u = coIP hm z z := by
    rw [← gramM_quad hm z z]
    unfold weylIP_R
    have hmul : (gramM hm).mulVec z = u := by
      simp [z, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (gramM_det_unit hm)]
    rw [hmul, dotProduct_comm]
  rw [heq]; exact coIP_pos hm hz0

lemma weylIP_R_cs (hm : Shape G w D) {u v : Fin r → ℝ} (hv : v ≠ 0)
    (hnp : ∀ c : ℝ, u ≠ c • v) :
    weylIP_R hm u v ^ 2 < weylIP_R hm u u * weylIP_R hm v v := by
  have hsub_l (a b c : Fin r → ℝ) : weylIP_R hm (a - b) c = weylIP_R hm a c - weylIP_R hm b c := by
    rw [sub_eq_add_neg, weylIP_R_add_left, show -b = (-1 : ℝ) • b by simp,
      weylIP_R_smul_left]; ring
  have hsub_r (a b c : Fin r → ℝ) : weylIP_R hm a (b - c) = weylIP_R hm a b - weylIP_R hm a c := by
    rw [weylIP_R_comm, hsub_l, weylIP_R_comm hm b, weylIP_R_comm hm c]
  have hsm_r (c : ℝ) (a b : Fin r → ℝ) : weylIP_R hm a (c • b) = c * weylIP_R hm a b := by
    rw [weylIP_R_comm, weylIP_R_smul_left, weylIP_R_comm]
  let c0 := weylIP_R hm u v / weylIP_R hm v v
  have hvpos := weylIP_R_pos hm hv
  have hpos := weylIP_R_pos hm (sub_ne_zero.mpr (hnp c0))
  rw [hsub_l, hsub_r, hsub_r, weylIP_R_smul_left, hsm_r, hsm_r, weylIP_R_smul_left,
    weylIP_R_comm hm v u] at hpos
  have : 0 < weylIP_R hm u u - weylIP_R hm u v ^ 2 / weylIP_R hm v v := by
    have : 2 * c0 * weylIP_R hm u v - c0 ^ 2 * weylIP_R hm v v =
        weylIP_R hm u v ^ 2 / weylIP_R hm v v := by unfold c0; field_simp; ring
    linarith
  have hm' := mul_lt_mul_of_pos_right this hvpos
  rw [zero_mul, sub_mul, div_mul_cancel₀ _ hvpos.ne'] at hm'
  linarith

lemma weylIP_comm (hm : Shape G w D) (x y : TcV.X r) : weylIP hm x y = weylIP hm y x :=
  weylIP_R_comm hm _ _

lemma weylIP_add_left (hm : Shape G w D) (x y z : TcV.X r) :
    weylIP hm (x + y) z = weylIP hm x z + weylIP hm y z := by
  unfold weylIP
  have : (fun j : Fin r => ((x + y) j : ℝ)) = (fun j => (x j : ℝ)) + (fun j => (y j : ℝ)) := by
    funext j; simp
  rw [this, weylIP_R_add_left]

lemma weylIP_zsmul_left (hm : Shape G w D) (c : ℤ) (x y : TcV.X r) :
    weylIP hm (c • x) y = (c : ℝ) * weylIP hm x y := by
  unfold weylIP
  have : (fun j : Fin r => ((c • x) j : ℝ)) = (c : ℝ) • (fun j => (x j : ℝ)) := by
    funext j; simp
  rw [this, weylIP_R_smul_left]

lemma weylIP_pos (hm : Shape G w D) {x : TcV.X r} (hx : x ≠ 0) : 0 < weylIP hm x x :=
  weylIP_R_pos hm fun h => hx (funext fun j => Int.cast_eq_zero.mp (congrFun h j))

lemma weylIP_refX (hm : Shape G w D) {d : TcV.X r × TcV.X r} (hd : d ∈ D) (h2d : TcV.pair d.1 d.2 = 2)
    (x y : TcV.X r) : weylIP hm (refX d x) (refX d y) = weylIP hm x y := by
  let S : Matrix (Fin r) (Fin r) ℝ :=
    Matrix.of fun j m => (1 : Matrix (Fin r) (Fin r) ℝ) j m - (d.2 j : ℝ) * (d.1 m : ℝ)
  have hS_mulVec (u : Fin r → ℝ) :
      S.mulVec u = fun j => u j - (∑ m : Fin r, (d.1 m : ℝ) * u m) * (d.2 j : ℝ) := by
    funext j
    simp only [Matrix.mulVec, dotProduct, S, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib,
      Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Finset.sum_mul]
    congr 1; exact Finset.sum_congr rfl fun m _ => by ring
  have hST_mulVec (z : TcV.X r) :
      Sᵀ.mulVec (fun j => (z j : ℝ)) = fun j => ((refX d z) j : ℝ) := by
    funext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, S, Matrix.of_apply,
      sub_mul, Finset.sum_sub_distrib, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, refX, TcV.pair, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Int.cast_sub, Int.cast_mul, Int.cast_sum, Finset.sum_mul]
    congr 1; exact Finset.sum_congr rfl fun m _ => by ring
  have hS2 : S * S = 1 := by
    have h2R : ∑ m : Fin r, (d.1 m : ℝ) * (d.2 m : ℝ) = 2 := by exact_mod_cast h2d
    ext j k
    simp only [Matrix.mul_apply, S, Matrix.of_apply, sub_mul, mul_sub, Finset.sum_sub_distrib,
      Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hmid : ∑ m : Fin r, (d.2 j : ℝ) * (d.1 m : ℝ) * ((d.2 m : ℝ) * (d.1 k : ℝ)) =
        2 * ((d.2 j : ℝ) * (d.1 k : ℝ)) := by
      calc ∑ m : Fin r, (d.2 j : ℝ) * (d.1 m : ℝ) * ((d.2 m : ℝ) * (d.1 k : ℝ))
        = (∑ m : Fin r, (d.1 m : ℝ) * (d.2 m : ℝ)) * ((d.2 j : ℝ) * (d.1 k : ℝ)) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun m _ => by ring
        _ = 2 * ((d.2 j : ℝ) * (d.1 k : ℝ)) := by rw [h2R]
    rw [hmid]; ring
  have hSGS : Sᵀ * gramM hm * S = gramM hm := by
    ext j k
    have h1 : dotProduct (Pi.single j 1) ((Sᵀ * gramM hm * S).mulVec (Pi.single k 1)) =
        (Sᵀ * gramM hm * S) j k := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    have h2 : dotProduct (Pi.single j 1) ((gramM hm).mulVec (Pi.single k 1)) = gramM hm j k := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [← h1, ← h2, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
      gramM_quad, gramM_quad, hS_mulVec, hS_mulVec]
    exact coIP_refCo hm hd _ _
  have hSinvS : S * (gramM hm)⁻¹ * Sᵀ = (gramM hm)⁻¹ := by
    have hmul : gramM hm * (S * (gramM hm)⁻¹ * Sᵀ) = 1 := by
      calc gramM hm * (S * (gramM hm)⁻¹ * Sᵀ)
        = (Sᵀ * gramM hm * S) * (S * (gramM hm)⁻¹ * Sᵀ) := by rw [hSGS]
        _ = Sᵀ * gramM hm * (S * S) * (gramM hm)⁻¹ * Sᵀ := by simp only [Matrix.mul_assoc]
        _ = Sᵀ * (gramM hm * (gramM hm)⁻¹) * Sᵀ := by rw [hS2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Sᵀ * Sᵀ := by rw [Matrix.mul_nonsing_inv _ (gramM_det_unit hm), Matrix.mul_one]
        _ = (S * S)ᵀ := (Matrix.transpose_mul S S).symm
        _ = 1 := by rw [hS2, Matrix.transpose_one]
    calc S * (gramM hm)⁻¹ * Sᵀ
      = (gramM hm)⁻¹ * (gramM hm * (S * (gramM hm)⁻¹ * Sᵀ)) := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (gramM_det_unit hm), Matrix.one_mul]
      _ = (gramM hm)⁻¹ := by rw [hmul, Matrix.mul_one]
  unfold weylIP weylIP_R
  rw [← hST_mulVec x, ← hST_mulVec y]
  calc dotProduct (Sᵀ.mulVec (fun j => (x j : ℝ)))
          ((gramM hm)⁻¹.mulVec (Sᵀ.mulVec (fun j => (y j : ℝ))))
    = dotProduct ((fun j => (x j : ℝ)) |> (Sᵀ.mulVec))
          (((gramM hm)⁻¹ * Sᵀ).mulVec (fun j => (y j : ℝ))) := by
        rw [Matrix.mulVec_mulVec]
    _ = dotProduct (fun j => (x j : ℝ))
          ((S * ((gramM hm)⁻¹ * Sᵀ)).mulVec (fun j => (y j : ℝ))) := by
        rw [Matrix.dotProduct_mulVec]
        have hvt : Matrix.vecMul (Sᵀ.mulVec (fun j => (x j : ℝ))) ((gramM hm)⁻¹ * Sᵀ) =
            Matrix.vecMul (fun j => (x j : ℝ)) (S * ((gramM hm)⁻¹ * Sᵀ)) := by
          rw [← Matrix.vecMul_transpose Sᵀ (fun j => (x j : ℝ)), Matrix.transpose_transpose,
            Matrix.vecMul_vecMul]
        rw [hvt, Matrix.dotProduct_mulVec]
    _ = dotProduct (fun j => (x j : ℝ)) ((gramM hm)⁻¹.mulVec (fun j => (y j : ℝ))) := by
        rw [← Matrix.mul_assoc, hSinvS]

lemma weylIP_pair (hm : Shape G w D) {d : TcV.X r × TcV.X r} (hd : d ∈ D)
    (h2d : TcV.pair d.1 d.2 = 2) (x : TcV.X r) :
    (TcV.pair x d.2 : ℝ) * weylIP hm d.1 d.1 = 2 * weylIP hm x d.1 := by
  have he := weylIP_refX hm hd h2d x d.1
  have hr1 : refX d d.1 = -d.1 := by
    unfold refX; rw [h2d, two_smul]; abel
  have hneg_r (a b : TcV.X r) : weylIP hm a (-b) = -weylIP hm a b := by
    rw [weylIP_comm, show -b = (-1 : ℤ) • b by simp, weylIP_zsmul_left, weylIP_comm]; simp
  have hsub_l (a b c : TcV.X r) : weylIP hm (a - b) c = weylIP hm a c - weylIP hm b c := by
    rw [sub_eq_add_neg, weylIP_add_left, weylIP_comm hm (-b), hneg_r, weylIP_comm hm c]; ring
  rw [hr1, show refX d x = x - TcV.pair x d.2 • d.1 from rfl, hneg_r, hsub_l,
    weylIP_zsmul_left] at he
  linarith

lemma weylIP_cs (hm : Shape G w D) {x y : TcV.X r} (hy : y ≠ 0)
    (hnp : ∀ c : ℝ, (fun j => (x j : ℝ)) ≠ c • (fun j => (y j : ℝ))) :
    weylIP hm x y ^ 2 < weylIP hm x x * weylIP hm y y :=
  weylIP_R_cs hm (fun h => hy (funext fun j => Int.cast_eq_zero.mp (congrFun h j))) hnp

lemma simple_pair_nonpos (hm : Shape G w D) (hr : Refl D) (h2 : Two D)
    (huniq : ∀ d ∈ D, ∀ e ∈ D, (d.1 = e.1 ∨ d.2 = e.2) → d = e)
    (hno2 : ∀ d ∈ D, ∀ e ∈ D, e.1 ≠ (2 : ℤ) • d.1 ∧ e.2 ≠ (2 : ℤ) • d.2)
    (hh : Reg D h) :
    let pos := D.filter fun d => 0 < TcV.pair d.1 h
    let S0 := pos.filter fun d => ∀ a ∈ pos, ∀ b ∈ pos, d.1 ≠ a.1 + b.1
    ∀ {s t : TcV.X r × TcV.X r}, s ∈ S0 → t ∈ S0 → s ≠ t → TcV.pair s.1 t.2 ≤ 0 := by
  intro pos S0 s t hs ht hne
  letI : Finite ↥(WY.WG (TcV.gd G)) := wg_finite (TcV.gd G)
  letI : Fintype ↥(WY.WG (TcV.gd G)) := Fintype.ofFinite _
  by_contra! hpos
  have hsD : s ∈ D := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1
  have htD : t ∈ D := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
  have hsp : 0 < TcV.pair s.1 h := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2
  have htp : 0 < TcV.pair t.1 h := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
  have hs0 : s.1 ≠ 0 := fun e => by have := h2 s hsD; simp [e, TcV.pair] at this
  have ht0 : t.1 ≠ 0 := fun e => by have := h2 t htD; simp [e, TcV.pair] at this
  have hip_pos : 0 < weylIP hm s.1 t.1 := by
    have := weylIP_pair hm htD (h2 t htD) s.1
    have htp' : 0 < weylIP hm t.1 t.1 := weylIP_pos hm ht0
    have hk : (0 : ℝ) < (TcV.pair s.1 t.2 : ℝ) := Int.cast_pos.mpr hpos
    nlinarith
  have hl_pos : 0 < TcV.pair t.1 s.2 := by
    have := weylIP_pair hm hsD (h2 s hsD) t.1
    have hsp' : 0 < weylIP hm s.1 s.1 := weylIP_pos hm hs0
    rw [weylIP_comm hm t.1 s.1] at this
    have : (0 : ℝ) < (TcV.pair t.1 s.2 : ℝ) := by nlinarith
    exact Int.cast_pos.mp this
  -- Cauchy-Schwarz: pair s.1 t.2 * pair t.1 s.2 < 4
  have hcs : weylIP hm s.1 t.1 ^ 2 < weylIP hm s.1 s.1 * weylIP hm t.1 t.1 := by
    apply weylIP_cs hm ht0
    intro c hc
    have h0 (j : Fin r) : (s.1 j : ℝ) = c * (t.1 j : ℝ) := congrFun hc j
    have hpair_eq (y : TcV.X r) : (TcV.pair s.1 y : ℝ) = c * (TcV.pair t.1 y : ℝ) := by
      simp only [TcV.pair, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [h0 j, mul_assoc]
    have e1 := hpair_eq t.2
    have e2 := hpair_eq s.2
    rw [h2 t htD, Int.cast_ofNat] at e1
    rw [h2 s hsD, Int.cast_ofNat] at e2
    have hkl : (TcV.pair s.1 t.2 : ℝ) * (TcV.pair t.1 s.2 : ℝ) = 4 := by
      calc (TcV.pair s.1 t.2 : ℝ) * (TcV.pair t.1 s.2 : ℝ)
        = c * 2 * (TcV.pair t.1 s.2 : ℝ) := by rw [e1]
        _ = 2 * (c * (TcV.pair t.1 s.2 : ℝ)) := by ring
        _ = 2 * 2 := by rw [← e2]
        _ = 4 := by norm_num
    have hklZ : TcV.pair s.1 t.2 * TcV.pair t.1 s.2 = 4 := by exact_mod_cast hkl
    have hne1 : s.1 ≠ t.1 := fun eq => hne (huniq s hsD t htD (Or.inl eq))
    have hcases : (TcV.pair s.1 t.2 = 1 ∧ TcV.pair t.1 s.2 = 4) ∨
        (TcV.pair s.1 t.2 = 2 ∧ TcV.pair t.1 s.2 = 2) ∨
        (TcV.pair s.1 t.2 = 4 ∧ TcV.pair t.1 s.2 = 1) := by
      have hle4 : TcV.pair s.1 t.2 ≤ 4 := by nlinarith
      interval_cases h1 : TcV.pair s.1 t.2 <;> omega
    rcases hcases with ⟨hk1, _⟩ | ⟨hk2, _⟩ | ⟨hk4, _⟩
    · have hch : c = (1 / 2 : ℝ) := by rw [hk1] at e1; push_cast at e1; linarith
      exact (hno2 s hsD t htD).1 (funext fun j => by
        have : (t.1 j : ℝ) = (2 : ℝ) * (s.1 j : ℝ) := by have := h0 j; rw [hch] at this; linarith
        change t.1 j = 2 * s.1 j; exact_mod_cast this)
    · have hch : c = 1 := by rw [hk2] at e1; push_cast at e1; linarith
      exact hne1 (funext fun j => by have := h0 j; rw [hch, one_mul] at this; exact_mod_cast this)
    · have hch : c = 2 := by rw [hk4] at e1; push_cast at e1; linarith
      exact (hno2 t htD s hsD).1 (funext fun j => by
        have : (s.1 j : ℝ) = (2 : ℝ) * (t.1 j : ℝ) := by have := h0 j; rw [hch] at this; linarith
        change s.1 j = 2 * t.1 j; exact_mod_cast this)
  have h1 := weylIP_pair hm htD (h2 t htD) s.1
  have h2' := weylIP_pair hm hsD (h2 s hsD) t.1
  rw [weylIP_comm hm t.1 s.1] at h2'
  have hprod : (TcV.pair s.1 t.2 * TcV.pair t.1 s.2 : ℝ) < 4 := by
    have hspos := weylIP_pos hm hs0
    have htpos := weylIP_pos hm ht0
    nlinarith
  have hprodZ : TcV.pair s.1 t.2 * TcV.pair t.1 s.2 < 4 := by exact_mod_cast hprod
  have hk_or_l : TcV.pair s.1 t.2 = 1 ∨ TcV.pair t.1 s.2 = 1 := by
    have hlt4 : TcV.pair s.1 t.2 ≤ 3 := by nlinarith
    interval_cases h1 : TcV.pair s.1 t.2
    · left; rfl
    · right; nlinarith
    · right; nlinarith
  have hdiff : ∃ u ∈ D, u.1 = s.1 - t.1 := by
    rcases hk_or_l with hk1 | hl1
    · refine ⟨_, hr t htD s hsD, ?_⟩; simp [hk1]
    · have hts := hr s hsD t htD
      refine ⟨_, negative hr h2 hts, ?_⟩; simp [hl1]
  obtain ⟨u, huD, hu1⟩ := hdiff
  have hunz := hh u huD
  rcases lt_or_gt_of_ne hunz with hlt | hgt
  · have hneg : (-u.1, -u.2) ∈ pos :=
      Finset.mem_filter.mpr ⟨negative hr h2 huD, by rw [pneg]; omega⟩
    exact (Finset.mem_filter.mp ht).2 (-u.1, -u.2) hneg s (Finset.mem_filter.mp hs).1
      (by change t.1 = -u.1 + s.1; rw [hu1]; abel)
  · have hpos' : u ∈ pos := Finset.mem_filter.mpr ⟨huD, hgt⟩
    exact (Finset.mem_filter.mp hs).2 u hpos' t (Finset.mem_filter.mp ht).1
      (by change s.1 = u.1 + t.1; rw [hu1]; abel)

lemma pos_sum_simple (hh : Reg D h) {d : TcV.X r × TcV.X r}
    (hd : d ∈ D.filter fun d => 0 < TcV.pair d.1 h) :
    let pos := D.filter fun d => 0 < TcV.pair d.1 h
    let S0 := pos.filter fun d => ∀ a ∈ pos, ∀ b ∈ pos, d.1 ≠ a.1 + b.1
    ∃ c : (TcV.X r × TcV.X r) → ℕ, (∀ s, c s ≠ 0 → s ∈ S0) ∧
      (∃ s ∈ S0, 0 < c s) ∧ d.1 = ∑ s ∈ S0, (c s : ℤ) • s.1 := by
  classical
  intro pos S0
  generalize hm : (TcV.pair d.1 h).toNat = m
  induction m using Nat.strongRecOn generalizing d with
  | ind m ih =>
    have hdp : 0 < TcV.pair d.1 h := (Finset.mem_filter.mp hd).2
    by_cases hsim : d ∈ S0
    · refine ⟨fun s => if s = d then 1 else 0, fun s hs => by
        by_contra hns; simp [show s ≠ d from fun he => hns (he ▸ hsim)] at hs,
        ⟨d, hsim, by simp⟩, by simp [hsim]⟩
    · have hex : ∃ a ∈ pos, ∃ b ∈ pos, d.1 = a.1 + b.1 := by
        by_contra hno
        push Not at hno
        exact hsim (Finset.mem_filter.mpr ⟨hd, hno⟩)
      obtain ⟨a, ha, b, hb, heq⟩ := hex
      have hap : 0 < TcV.pair a.1 h := (Finset.mem_filter.mp ha).2
      have hbp : 0 < TcV.pair b.1 h := (Finset.mem_filter.mp hb).2
      have hsum : TcV.pair d.1 h = TcV.pair a.1 h + TcV.pair b.1 h := by
        rw [heq, pair_add_l]
      obtain ⟨ca, hcaS, hcaP, hcaE⟩ := ih (TcV.pair a.1 h).toNat (by omega) ha rfl
      obtain ⟨cb, hcbS, _, hcbE⟩ := ih (TcV.pair b.1 h).toNat (by omega) hb rfl
      refine ⟨fun s => ca s + cb s, fun s hs => by
        by_cases h1 : ca s = 0
        · exact hcbS s (by intro h2; exact hs (by simp [h1, h2]))
        · exact hcaS s h1,
        let ⟨s, hs, hsp⟩ := hcaP; ⟨s, hs, by dsimp; omega⟩, ?_⟩
      rw [heq, hcaE, hcbE, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => by rw [Nat.cast_add, add_smul]

lemma simple_lin_indep (hm : Shape G w D) (hr : Refl D) (h2 : Two D)
    (huniq : ∀ d ∈ D, ∀ e ∈ D, (d.1 = e.1 ∨ d.2 = e.2) → d = e)
    (hno2 : ∀ d ∈ D, ∀ e ∈ D, e.1 ≠ (2 : ℤ) • d.1 ∧ e.2 ≠ (2 : ℤ) • d.2)
    (hh : Reg D h) :
    let pos := D.filter fun d => 0 < TcV.pair d.1 h
    let S0 := pos.filter fun d => ∀ a ∈ pos, ∀ b ∈ pos, d.1 ≠ a.1 + b.1
    LinearIndependent ℝ (fun s : ↥S0 => fun j : Fin r => (s.val.1 j : ℝ)) := by
  intro pos S0
  have hnp : ∀ s ∈ S0, ∀ t ∈ S0, s ≠ t → weylIP hm s.1 t.1 ≤ 0 := by
    intro s hs t ht hne
    have htD : t ∈ D := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
    have ht0 : t.1 ≠ 0 := fun e => by have := h2 t htD; simp [e, TcV.pair] at this
    have h1 := weylIP_pair hm htD (h2 t htD) s.1
    have hle : (TcV.pair s.1 t.2 : ℝ) ≤ 0 :=
      Int.cast_nonpos.mpr (simple_pair_nonpos hm hr h2 huniq hno2 hh hs ht hne)
    have htp := weylIP_pos hm ht0
    nlinarith
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let P : Finset ↥S0 := Finset.univ.filter fun s => 0 < c s
  let N : Finset ↥S0 := Finset.univ.filter fun s => c s < 0
  let v : Fin r → ℝ := ∑ s ∈ P, c s • (fun j => (s.val.1 j : ℝ))
  have hv_eq : v = ∑ t ∈ N, (-c t) • (fun j => (t.val.1 j : ℝ)) := by
    have hsplit : ∑ s : ↥S0, c s • (fun j => (s.val.1 j : ℝ)) =
        (∑ s ∈ P, c s • (fun j => (s.val.1 j : ℝ))) +
        (∑ t ∈ N, c t • (fun j => (t.val.1 j : ℝ))) := by
      have hunion : Finset.univ = P ∪ N ∪ Finset.univ.filter (fun s : ↥S0 => c s = 0) := by
        ext s; simp only [P, N, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
        rcases lt_trichotomy (c s) 0 with h | h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
        · exact Or.inl (Or.inl h)
      have hd1 : Disjoint P N := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith
      have hd2 : Disjoint (P ∪ N) (Finset.univ.filter fun s : ↥S0 => c s = 0) :=
        Finset.disjoint_left.mpr fun s hs hz => by
          have hc0 := (Finset.mem_filter.mp hz).2
          rcases Finset.mem_union.mp hs with hp | hn
          · linarith [(Finset.mem_filter.mp hp).2]
          · linarith [(Finset.mem_filter.mp hn).2]
      rw [hunion, Finset.sum_union hd2, Finset.sum_union hd1,
        Finset.sum_eq_zero (s := Finset.univ.filter fun s : ↥S0 => c s = 0) (fun s hs => by
          have hz : c s = 0 := (Finset.mem_filter.mp hs).2
          rw [hz, zero_smul]), add_zero]
    rw [hc] at hsplit
    have := eq_neg_of_add_eq_zero_left hsplit.symm
    simpa [v, ← Finset.sum_neg_distrib, neg_smul] using this
  have hsum_l (S1 : Finset ↥S0) (a : ↥S0 → ℝ) (y : Fin r → ℝ) :
      weylIP_R hm (∑ s ∈ S1, a s • fun j => (s.val.1 j : ℝ)) y =
      ∑ s ∈ S1, a s * weylIP_R hm (fun j => (s.val.1 j : ℝ)) y := by
    classical
    induction S1 using Finset.induction_on with
    | empty => simp [weylIP_R]
    | @insert s S1 hs ih =>
      rw [Finset.sum_insert hs, Finset.sum_insert hs, weylIP_R_add_left, weylIP_R_smul_left, ih]
  have hsum_r (S2 : Finset ↥S0) (b : ↥S0 → ℝ) (x : Fin r → ℝ) :
      weylIP_R hm x (∑ t ∈ S2, b t • fun j => (t.val.1 j : ℝ)) =
      ∑ t ∈ S2, b t * weylIP_R hm x (fun j => (t.val.1 j : ℝ)) := by
    rw [weylIP_R_comm, hsum_l]
    exact Finset.sum_congr rfl fun t _ => by rw [weylIP_R_comm]
  have hle0 : weylIP_R hm v v ≤ 0 := by
    have hsplit : weylIP_R hm v (∑ t ∈ N, (-c t) • fun j => (t.val.1 j : ℝ)) ≤ 0 := by
      rw [show v = ∑ s ∈ P, c s • fun j => (s.val.1 j : ℝ) from rfl, hsum_l]
      refine Finset.sum_nonpos fun s hs => ?_
      rw [hsum_r, Finset.mul_sum]
      refine Finset.sum_nonpos fun t ht => ?_
      have hsp := (Finset.mem_filter.mp hs).2
      have htn := (Finset.mem_filter.mp ht).2
      have hne : s.val ≠ t.val := fun eq => by
        have : s = t := Subtype.ext eq; subst this; linarith
      have : weylIP_R hm (fun j => (s.val.1 j : ℝ)) (fun j => (t.val.1 j : ℝ)) =
          weylIP hm s.val.1 t.val.1 := rfl
      rw [this]
      exact mul_nonpos_of_nonneg_of_nonpos hsp.le
        (mul_nonpos_of_nonneg_of_nonpos (by linarith) (hnp s.val s.property t.val t.property hne))
    rwa [← hv_eq] at hsplit
  have hv0 : v = 0 := by
    by_contra hne
    exact absurd (weylIP_R_pos hm hne) (not_lt.mpr hle0)
  have hP0 : ∑ s ∈ P, c s * (TcV.pair s.val.1 h : ℝ) = 0 := by
    have := Finset.sum_eq_zero (s := Finset.univ) fun j (_ : j ∈ Finset.univ) =>
      show v j * (h j : ℝ) = 0 by rw [congrFun hv0 j, Pi.zero_apply, zero_mul]
    simp only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul] at this
    rw [Finset.sum_comm] at this
    convert this using 1
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [TcV.pair, Finset.mul_sum, mul_assoc]
  have hN0 : ∑ t ∈ N, (-c t) * (TcV.pair t.val.1 h : ℝ) = 0 := by
    have := Finset.sum_eq_zero (s := Finset.univ) fun j (_ : j ∈ Finset.univ) =>
      show (∑ t ∈ N, (-c t) • (fun j => (t.val.1 j : ℝ))) j * (h j : ℝ) = 0 by
        rw [← hv_eq, congrFun hv0 j, Pi.zero_apply, zero_mul]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul] at this
    rw [Finset.sum_comm] at this
    convert this using 1
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [TcV.pair, Finset.mul_sum, mul_assoc]
  intro s
  rcases lt_trichotomy (c s) 0 with hn | hz | hp
  · have hmem : s ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩
    have hpos_t : ∀ t ∈ N, 0 ≤ (-c t) * (TcV.pair t.val.1 h : ℝ) := fun t ht =>
      mul_nonneg (by linarith [(Finset.mem_filter.mp ht).2])
        (by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp t.property).1).2.le)
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hpos_t).mp hN0 s hmem
    have hsp : (0 : ℝ) < (TcV.pair s.val.1 h : ℝ) :=
      Int.cast_pos.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp s.property).1).2
    linarith [(mul_eq_zero.mp h0).resolve_right hsp.ne']
  · exact hz
  · have hmem : s ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
    have hpos_s : ∀ t ∈ P, 0 ≤ c t * (TcV.pair t.val.1 h : ℝ) := fun t ht =>
      mul_nonneg (Finset.mem_filter.mp ht).2.le
        (by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp t.property).1).2.le)
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hpos_s).mp hP0 s hmem
    have hsp : (0 : ℝ) < (TcV.pair s.val.1 h : ℝ) :=
      Int.cast_pos.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp s.property).1).2
    linarith [(mul_eq_zero.mp h0).resolve_right hsp.ne']

lemma exists_cochar_on_simple (hm : Shape G w D) (hr : Refl D) (h2 : Two D)
    (huniq : ∀ d ∈ D, ∀ e ∈ D, (d.1 = e.1 ∨ d.2 = e.2) → d = e)
    (hno2 : ∀ d ∈ D, ∀ e ∈ D, e.1 ≠ (2 : ℤ) • d.1 ∧ e.2 ≠ (2 : ℤ) • d.2)
    (hh : Reg D h)
    (I : Finset (TcV.X r × TcV.X r)) :
    let pos := D.filter fun d => 0 < TcV.pair d.1 h
    let S0 := pos.filter fun d => ∀ a ∈ pos, ∀ b ∈ pos, d.1 ≠ a.1 + b.1
    ∃ (b0 : TcV.X r) (M : ℕ), 0 < M ∧
      ∀ s ∈ S0, TcV.pair s.1 b0 = if s ∈ I then 0 else (M : ℤ) := by
  intro pos S0
  have hliR := simple_lin_indep hm hr h2 huniq hno2 hh
  have hliQ : LinearIndependent ℚ (fun s : ↥S0 => fun j : Fin r => (s.val.1 j : ℚ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc s
    have hR : ∑ t : ↥S0, (c t : ℝ) • (fun j : Fin r => (t.val.1 j : ℝ)) = 0 := by
      funext j
      have := congrArg (Rat.cast (K := ℝ)) (congrFun hc j)
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
    exact Rat.cast_eq_zero.mp (Fintype.linearIndependent_iff.mp hliR (fun t => (c t : ℝ)) hR s)
  let L : (Fin r → ℚ) →ₗ[ℚ] (↥S0 → ℚ) :=
    { toFun := fun b s => ∑ j : Fin r, (s.val.1 j : ℚ) * b j
      map_add' := fun a b => by funext s; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c b => by funext s; simp [Finset.mul_sum, mul_left_comm] }
  have hsurj : Function.Surjective L := by
    by_contra hns
    have hlt : LinearMap.range L < ⊤ := lt_of_le_of_ne le_top fun he => hns (LinearMap.range_eq_top.mp he)
    obtain ⟨φ, hφ0, hφker⟩ : ∃ φ : (↥S0 → ℚ) →ₗ[ℚ] ℚ, φ ≠ 0 ∧ ∀ b, φ (L b) = 0 := by
      obtain ⟨v, hv⟩ : ∃ v : ↥S0 → ℚ, v ∉ LinearMap.range L := by
        by_contra! hall; exact hlt.ne (eq_top_iff.mpr fun v _ => hall v)
      obtain ⟨φ, hφL, hφv⟩ := Submodule.exists_le_ker_of_notMem hv
      exact ⟨φ, fun h0 => hφL (by simp [h0]), fun b => hφv ⟨b, rfl⟩⟩
    have hc0 : ∀ j : Fin r, ∑ s : ↥S0, φ (Pi.single s 1) * (s.val.1 j : ℚ) = 0 := by
      intro j
      have := hφker (Pi.single j 1)
      have hLj : L (Pi.single j 1) = ∑ s : ↥S0, (s.val.1 j : ℚ) • Pi.single s 1 := by
        funext s; simp [L, Finset.sum_apply, Pi.single_apply]
      rw [hLj, map_sum] at this
      simpa [map_smul, smul_eq_mul, mul_comm] using this
    have hall0 := Fintype.linearIndependent_iff.mp hliQ (fun s => φ (Pi.single s 1))
      (funext fun j => by simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hc0 j)
    apply hφ0; apply LinearMap.ext; intro v
    have hv : v = ∑ s : ↥S0, v s • Pi.single s 1 := by
      funext s; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum]; simp [map_smul, hall0]
  obtain ⟨bQ, hbQ⟩ := hsurj (fun s => if s.val ∈ I then 0 else 1)
  let M : ℕ := ∏ j : Fin r, (bQ j).den
  have hMpos : 0 < M := Finset.prod_pos fun j _ => (bQ j).pos
  have hdvd : ∀ j : Fin r, ((bQ j).den : ℤ) ∣ (M : ℤ) := fun j =>
    Int.natCast_dvd_natCast.mpr (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
  let b0 : TcV.X r := fun j => (bQ j).num * ((M / (bQ j).den : ℕ) : ℤ)
  have hb0Q : ∀ j : Fin r, (b0 j : ℚ) = (M : ℚ) * bQ j := by
    intro j
    have hmul : ((bQ j).den : ℕ) * (M / (bQ j).den) = M :=
      Nat.mul_div_cancel' (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
    have hden0 : ((bQ j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (bQ j).pos.ne'
    simp only [b0, Int.cast_mul, Int.cast_natCast]
    rw [← Rat.num_div_den (bQ j), ← mul_div_assoc, eq_div_iff hden0]
    have hhm : ((bQ j).den : ℚ) * ((M / (bQ j).den : ℕ) : ℚ) = (M : ℚ) := by exact_mod_cast hmul
    rw [Rat.num_div_den (bQ j)]
    calc (bQ j).num * ((M / (bQ j).den : ℕ) : ℚ) * ((bQ j).den : ℚ)
      = (bQ j).num * (((bQ j).den : ℚ) * ((M / (bQ j).den : ℕ) : ℚ)) := by ring
      _ = (M : ℚ) * (bQ j).num := by rw [hhm]; ring
  refine ⟨b0, M, hMpos, fun s hs => ?_⟩
  have he : ((TcV.pair s.1 b0 : ℤ) : ℚ) = (M : ℚ) * L bQ ⟨s, hs⟩ := by
    simp only [TcV.pair, Int.cast_sum, Int.cast_mul, hb0Q, L, LinearMap.coe_mk, AddHom.coe_mk,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hLs := congrFun hbQ ⟨s, hs⟩
  rw [hLs] at he
  split_ifs with hI
  · simp [hI] at he; exact_mod_cast he
  · simp [hI] at he; exact_mod_cast he

end SimpleRootsAndParabolic

section ParabolicProps
variable {n r : ℕ} {B : Type} [Field B] [IsAlgClosed B]
variable {G : Subgroup (Matrix (Fin n) (Fin n) B)ˣ}
variable {w : Fin n → TcV.X r} {D : Finset (TcV.X r × TcV.X r)} {h : TcV.X r}

lemma parabolic_proper (hm : Shape G w D) (hr : Refl D) (h2 : Two D)
    {b : TcV.X r} (hex : ∃ e ∈ D, TcV.pair e.1 b ≠ 0) :
    parabSub G (degree w b) < G := by
  refine lt_of_le_of_ne (fun _ hx => hx.1) fun heq => ?_
  obtain ⟨e0, he0D, he0ne⟩ := hex
  obtain ⟨e, heD, heneg⟩ : ∃ e ∈ D, TcV.pair e.1 b < 0 := by
    rcases lt_or_gt_of_ne he0ne with hlt | hgt
    · exact ⟨e0, he0D, hlt⟩
    · exact ⟨(-e0.1, -e0.2), negative hr h2 he0D, by rw [pneg]; omega⟩
  obtain ⟨⟨_, A, hpin⟩, h2e, g, hg, hconj⟩ := (hm.2.2.2.2.2.2 e.1 e.2).mp heD
  have hgP : g ∈ parabSub G (degree w b) := heq.symm ▸ hg
  let refCo : TcV.X r → TcV.X r := fun z => z - TcV.pair e.1 z • e.2
  have hTconj (z : TcV.X r) (c : Bˣ) :
      g.val * TcV.T w (fun m => c ^ z m) * g.inv = TcV.T w (fun m => c ^ (refCo z) m) := by
    rw [hconj]
    congr 1; funext m
    have h1 : TcV.ev (fun j => c ^ z j) e.1 = c ^ TcV.pair e.1 z := by
      unfold TcV.ev TcV.pair
      simp only [← zpow_mul c]
      rw [prod_zpow_sum]
      congr 1; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [h1, ← zpow_mul c, div_eq_mul_inv, ← zpow_neg c, ← zpow_add c, ← sub_eq_add_neg]
    rfl
  have hdet_ne : g.val.det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit)
  have hperm : ∃ π : Equiv.Perm (Fin n), ∀ i : Fin n, g.val (π i) i ≠ 0 := by
    rw [Matrix.det_apply] at hdet_ne
    obtain ⟨π, _, hπ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdet_ne
    refine ⟨π, fun i => ?_⟩
    have hprod : ∏ j : Fin n, g.val (π j) j ≠ 0 := fun hz => hπ (by simp [hz])
    exact Finset.prod_ne_zero_iff.mp hprod i (Finset.mem_univ i)
  obtain ⟨π, hπ⟩ := hperm
  have hle_deg (i : Fin n) : degree w (refCo b) (π i) ≤ degree w b (π i) := by
    have hdeg_eq (c : Bˣ) : c ^ degree w b i = c ^ degree w (refCo b) (π i) := by
      have hm_eq : g.val * TcV.T w (fun m => c ^ b m) =
          TcV.T w (fun m => c ^ (refCo b) m) * g.val := by
        have := congrArg (· * g.val) (hTconj b c)
        simpa [Matrix.mul_assoc, g.inv_val, Matrix.mul_one] using this
      have hij := congrArg (fun M : Matrix (Fin n) (Fin n) B => M (π i) i) hm_eq
      rw [RPar.Roots.Tpow w c b, RPar.Roots.Tpow w c (refCo b)] at hij
      simp only [WY.pt, Matrix.mul_diagonal, Matrix.diagonal_mul] at hij
      have hval := mul_left_cancel₀ (hπ i)
        (show g.val (π i) i * ((c ^ degree w b i : Bˣ) : B) =
          g.val (π i) i * ((c ^ degree w (refCo b) (π i) : Bˣ) : B) by rw [hij, mul_comm])
      exact Units.ext hval
    have h1 := zpow_unique (B := B) hdeg_eq
    have h2' : degree w b i ≤ degree w b (π i) := by
      by_contra hlt; push Not at hlt
      exact hπ i (hgP.2 (π i) i hlt)
    linarith
  have hall_nonpos (j : Fin n) : TcV.pair (w j) e.2 ≤ 0 := by
    obtain ⟨i, rfl⟩ := π.surjective j
    have h := hle_deg i
    have hsub : degree w (refCo b) (π i) = degree w b (π i) - TcV.pair e.1 b * TcV.pair (w (π i)) e.2 := by
      simp only [degree, refCo, pair_sub_r, pair_smul_r]
    rw [hsub] at h
    have : 0 ≤ TcV.pair e.1 b * TcV.pair (w (π i)) e.2 := by linarith
    nlinarith
  obtain ⟨i, j, _, hij⟩ := pinEntry hpin
  have hsum0 : ∑ k : Fin n, TcV.pair (w k) e.2 = 0 := by
    have hdeg_sum (c : Bˣ) : c ^ (∑ k : Fin n, TcV.pair (w k) e.2) =
        c ^ (∑ k : Fin n, TcV.pair (w k) (refCo e.2)) := by
      have hd := congrArg Matrix.det (hTconj e.2 c)
      have hdet_l : (g.val * TcV.T w (fun m => c ^ e.2 m) * g.inv).det =
          (TcV.T w (fun m => c ^ e.2 m)).det := by
        rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, g.val_inv,
          Matrix.det_one, one_mul]
      rw [hdet_l, RPar.Roots.Tpow w c e.2, RPar.Roots.Tpow w c (refCo e.2)] at hd
      simp only [WY.pt, Matrix.det_diagonal] at hd
      have hprod_eq (f : Fin n → ℤ) :
          ∏ k : Fin n, ((c ^ f k : Bˣ) : B) = ((c ^ ∑ k : Fin n, f k : Bˣ) : B) := by
        rw [← prod_zpow_sum Finset.univ c f]
        exact (map_prod (Units.coeHom B) (fun k => c ^ f k) Finset.univ).symm
      apply Units.ext
      change ((c ^ ∑ k : Fin n, degree w e.2 k : Bˣ) : B) =
        ((c ^ ∑ k : Fin n, degree w (refCo e.2) k : Bˣ) : B)
      rw [← hprod_eq (degree w e.2), ← hprod_eq (degree w (refCo e.2))]
      simpa [degree] using hd
    have h1 := zpow_unique (B := B) hdeg_sum
    have h2' : ∑ k : Fin n, TcV.pair (w k) (refCo e.2) = -∑ k : Fin n, TcV.pair (w k) e.2 := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ => by
        simp only [refCo, h2e, pair_sub_r, pair_smul_r]; ring
    omega
  have hall0 (k : Fin n) : TcV.pair (w k) e.2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonpos fun m _ => hall_nonpos m).mp hsum0 k (Finset.mem_univ k)
  have h20 : TcV.pair e.1 e.2 = 0 := by
    rw [← hij, pair_sub_l, hall0 i, hall0 j, sub_self]
  linarith

lemma parabolic_has_borel (hm : Shape G w D) (hr : Refl D) (h2 : Two D) (hh : Reg D h)
    {T : TorusChart r G} (ht : ∀ t, (T.t t).val = TcV.T w t) (b : TcV.X r) :
    ∃ D0 : Subgroup (Matrix (Fin n) (Fin n) B)ˣ, D0 ≤ parabSub G (degree w b) ∧ IsBorelOf D0 G := by
  let M : ℤ := 1 + ∑ d ∈ D, |TcV.pair d.1 h|
  have hMbd : ∀ d ∈ D, |TcV.pair d.1 h| < M := fun d hd => by
    have := Finset.single_le_sum (fun x _ => abs_nonneg (TcV.pair x.1 h)) hd
    omega
  have hMpos : 0 < M := by
    have hnn : 0 ≤ ∑ d ∈ D, |TcV.pair d.1 h| := Finset.sum_nonneg fun x _ => abs_nonneg _
    omega
  let t0 : TcV.X r := M • b + h
  have ht0_pair (d : TcV.X r × TcV.X r) : TcV.pair d.1 t0 = M * TcV.pair d.1 b + TcV.pair d.1 h := by
    simp only [t0, pair_add_r, pair_smul_r]
  have ht0_reg : Reg D t0 := by
    intro d hd
    rw [ht0_pair]
    by_cases hb0 : TcV.pair d.1 b = 0
    · simpa [hb0] using hh d hd
    · have hbd := hMbd d hd
      have hge : M ≤ |M * TcV.pair d.1 b| := by
        rw [abs_mul, abs_of_pos hMpos]
        have : 1 ≤ |TcV.pair d.1 b| := Int.one_le_abs hb0
        calc M = M * 1 := (mul_one M).symm
          _ ≤ M * |TcV.pair d.1 b| := mul_le_mul_of_nonneg_left this hMpos.le
      intro h0
      have : |M * TcV.pair d.1 b| = |TcV.pair d.1 h| := by
        have := eq_neg_of_add_eq_zero_left h0; rw [this, abs_neg]
      omega
  have href : Refines D b t0 := by
    intro d hd hlt
    rw [ht0_pair]
    have hbd := hMbd d hd
    have hle : M * TcV.pair d.1 b ≤ -M := by
      calc M * TcV.pair d.1 b ≤ M * (-1) := mul_le_mul_of_nonneg_left (by omega) hMpos.le
        _ = -M := by ring
    have hrh : TcV.pair d.1 h ≤ |TcV.pair d.1 h| := le_abs_self _
    omega
  refine ⟨parabSub G (degree w t0), fun x hx => ⟨hx.1, ?_⟩, std_borel_isBorel hm ht0_reg ht⟩
  exact (high_iff _ _).mp (RPar.transferHigh (TcV.gd G) hm.irr hm.closed
    (hm.co t0) (hm.co b) (RPar.Roots.negIncl hm href) ⟨x, hx.1, rfl⟩ ((high_iff _ _).mpr hx.2))

end ParabolicProps

end
end IRPC
