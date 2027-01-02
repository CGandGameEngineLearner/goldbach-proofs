-- Adapted from the community proof Conjectures.LanglandsBridges.V4InnerRationalParabolicCocharacters.StdClassify in this repository.
-- Source revision 8fa8704ccaa999656a23ab15358d4ac9da0cd956, original Git blob dcfc3d33ffe9d79ffb1468841791bbe34558bd7a.
-- Import paths point to the compatible assembly copies. C3 is named PinOnlyC3 to avoid a declaration collision.
import Mathlib
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4RationalParabolicRadicalConjugacy
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4InnerRationalParabolicCocharacters.Alg
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4InnerRationalParabolicCocharacters.Parabolic
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4InnerRationalParabolicCocharacters.Classify

namespace IRPC
noncomputable section
open MvPolynomial Matrix Filter
open ResearchSupport.Defs.Ramanujan.PinOnlyC3
open FL PinLines RPar RPar.Roots LiuWeyl

private lemma ev_bind₁ {σ τ R : Type} [CommSemiring R] (a : τ → R)
    (f : σ → MvPolynomial τ R) (p : MvPolynomial σ R) :
    eval a (bind₁ f p) = eval (fun i => eval a (f i)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add u v hu hv => simp [map_add, hu, hv]
  | mul_X u i hu => simp [map_mul, hu]

private lemma inv_zpow_u {A : Type} [CommGroup A] (a : A) (k : ℤ) : a⁻¹ ^ k = (a ^ k)⁻¹ := by
  cases k with
  | ofNat m => simp
  | negSucc m => simp

section StdParabolicClassify
variable {n r : ℕ} {B : Type} [Field B] [IsAlgClosed B]
variable {G : Subgroup (Matrix (Fin n) (Fin n) B)ˣ}
variable {w : Fin n → TcV.X r} {D : Finset (TcV.X r × TcV.X r)} {h : TcV.X r}

private lemma refl_in_norm (hm : Shape G w D) {d : TcV.X r × TcV.X r} (hdD : d ∈ D) :
    ∃ gd ∈ G, WY.normal (TcV.pts G) gd.val ∧
      ∀ (z : TcV.X r) (c : Bˣ),
        gd.val * WY.pt (degree w z) c * gd.inv = WY.pt (degree w (z - TcV.pair d.1 z • d.2)) c := by
  obtain ⟨_, h2d, gd, hgdG, hconj⟩ := (hm.2.2.2.2.2.2 d.1 d.2).mp hdD
  have hTgd (z : TcV.X r) (c : Bˣ) :
      gd.val * WY.pt (degree w z) c * gd.inv = WY.pt (degree w (z - TcV.pair d.1 z • d.2)) c := by
    rw [← RPar.Roots.Tpow w c z, ← RPar.Roots.Tpow w c (z - TcV.pair d.1 z • d.2), hconj]
    congr 1; funext m
    have h1 : TcV.ev (fun j => c ^ z j) d.1 = c ^ TcV.pair d.1 z := by
      unfold TcV.ev TcV.pair; simp_rw [← RPar.Roots.tzpm c]; rw [prod_zpow_sum]
      exact congrArg (c ^ ·) (Finset.sum_congr rfl fun j _ => mul_comm _ _)
    rw [h1, ← RPar.Roots.tzpm c, div_eq_mul_inv, ← zpow_neg c, ← zpow_add c, ← sub_eq_add_neg]; rfl
  have hgd_norm : WY.normal (TcV.pts G) gd.val := by
    refine ⟨⟨gd, hgdG, rfl⟩, ?_, ?_⟩
    · rintro _ ⟨⟨u, hu, rfl⟩, hdu⟩
      obtain ⟨t, ht'⟩ := RPar.Roots.torus hm _ ⟨⟨u, hu, rfl⟩, hdu⟩
      have he : gd.val * u.val * gd.val⁻¹ = TcV.T w (fun i => t i / TcV.ev t d.1 ^ d.2 i) := by
        rw [ht', TcV.un_inv gd]; exact hconj t
      rw [he]
      exact ⟨⟨_, (hm.2.2.2.2.1 _).choose_spec.1, (hm.2.2.2.2.1 _).choose_spec.2⟩,
        fun i j hij => Matrix.diagonal_apply_ne _ hij⟩
    · rintro _ ⟨⟨u, hu, rfl⟩, hdu⟩
      obtain ⟨t, ht'⟩ := RPar.Roots.torus hm _ ⟨⟨u, hu, rfl⟩, hdu⟩
      let s := fun i => t i / TcV.ev t d.1 ^ d.2 i
      have hss (i) : s i / TcV.ev s d.1 ^ d.2 i = t i := by
        have hev : TcV.ev s d.1 = (TcV.ev t d.1)⁻¹ := by
          change ∏ j, (t j / TcV.ev t d.1 ^ d.2 j) ^ d.1 j = _
          simp only [div_zpow, Finset.prod_div_distrib, ← RPar.Roots.tzpm (TcV.ev t d.1)]
          rw [prod_zpow_sum, show ∑ j, d.2 j * d.1 j = TcV.pair d.1 d.2 by
            simp [TcV.pair, mul_comm], h2d]
          change TcV.ev t d.1 / TcV.ev t d.1 ^ (2 : ℤ) = _
          rw [show (2 : ℤ) = 1 + 1 by norm_num, zpow_add (TcV.ev t d.1), zpow_one,
            div_mul_eq_div_div, div_self', one_div]
        simp only [s, hev, inv_zpow (TcV.ev t d.1), div_inv_eq_mul, div_mul_cancel]
      have he : gd.val * TcV.T w s * gd.val⁻¹ = u.val := by
        rw [ht', TcV.un_inv gd, hconj s]; congr 1; funext i; exact hss i
      have he' : gd.val⁻¹ * u.val * gd.val = TcV.T w s := by
        have hdet := (Matrix.isUnit_iff_isUnit_det _).mp gd.isUnit
        rw [← he, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet,
          Matrix.mul_one, Matrix.nonsing_inv_mul_cancel_left _ _ hdet]
      rw [he']
      exact ⟨⟨_, (hm.2.2.2.2.1 _).choose_spec.1, (hm.2.2.2.2.1 _).choose_spec.2⟩,
        fun i j hij => Matrix.diagonal_apply_ne _ hij⟩
  exact ⟨gd, hgdG, hgd_norm, hTgd⟩

private lemma posStream_conj_by_normal (hm : Shape G w D)
    {T : TorusChart r G} (ht : ∀ t, (T.t t).val = TcV.T w t)
    {g : (Matrix (Fin n) (Fin n) B)ˣ} (hgG : g ∈ G)
    {φ : TcV.X r → TcV.X r}
    (hφ : ∀ z c, g.val * WY.pt (degree w z) c * g.inv = WY.pt (degree w (φ z)) c)
    (hφ_add : ∀ x y, φ (x + y) = φ x + φ y)
    (hφ_smul : ∀ (k : ℤ) x, φ (k • x) = k • φ x)
    {ψ : TcV.X r → TcV.X r} (hφψ : ∀ z, φ (ψ z) = z)
    (hψ_add : ∀ x y, ψ (x + y) = ψ x + ψ y)
    (hψ_smul : ∀ (k : ℤ) x, ψ (k • x) = k • ψ x)
    (α β : TcV.X r) (hαβ : ∀ z, TcV.pair α (ψ z) = TcV.pair β z)
    {x : (Matrix (Fin n) (Fin n) B)ˣ} (hx : x ∈ posStream T G α) :
    g * x * g⁻¹ ∈ posStream T G β := by
  have hsupp : ∀ Y ∈ supported T (posRay α), g.val * Y * g.inv ∈ supported T (posRay β) := by
    intro Y hY
    refine Submodule.span_induction
      (p := fun Z _ => g.val * Z * g.inv ∈ supported T (posRay β)) ?_ ?_ ?_ ?_ hY
    · rintro Z ⟨a, ⟨i, j, hi, hj, hab⟩, hZa⟩
      refine Submodule.subset_span ⟨fun m => TcV.pair a (ψ (Pi.single m 1)), ?_, ?_⟩
      · refine ⟨i, j, hi, hj, funext fun m => ?_⟩
        simp only [Pi.smul_apply, nsmul_eq_mul]
        have h1 : TcV.pair (j • a) (ψ (Pi.single m 1)) = TcV.pair (i • α) (ψ (Pi.single m 1)) := by
          rw [hab]
        have h2 : (j : ℤ) * TcV.pair a (ψ (Pi.single m 1)) = (i : ℤ) * β m := by
          rw [← Nat.cast_smul_eq_nsmul ℤ, ← Nat.cast_smul_eq_nsmul ℤ,
              pair_smul_l, pair_smul_l, hαβ] at h1
          rw [show TcV.pair β (Pi.single m 1) = β m by simp [TcV.pair, Pi.single_apply]] at h1
          exact h1
        exact h2.symm
      · intro t
        have hwt_entry : ∀ p q, Z p q ≠ 0 → ∀ z, degree w z p - degree w z q = TcV.pair a z :=
          fun p q hpq z => weight_entry_eq ht hZa z hpq
        have hT_ev (t : SplitPoints r B) :
            (T.t t).val * (g.val * Z * g.inv) * ((T.t t)⁻¹).val =
            (wtEval (fun m => TcV.pair a (ψ (Pi.single m 1))) t : B) • (g.val * Z * g.inv) := by
          have hconj_m (m : Fin r) (c : Bˣ) :
              g.inv * WY.pt (degree w (Pi.single m 1)) c * g.val =
              WY.pt (degree w (ψ (Pi.single m 1))) c := by
            have h1 := hφ (ψ (Pi.single m 1)) c
            rw [hφψ] at h1
            have hdet := (Matrix.isUnit_iff_isUnit_det _).mp g.isUnit
            rw [← h1, show g.inv = g.val⁻¹ from (TcV.un_inv g).symm,
              Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet,
              Matrix.mul_one, Matrix.nonsing_inv_mul_cancel_left _ _ hdet]
          have hdiag_conj (u : SplitPoints r B) (S : Finset (Fin r)) :
              g.inv * Matrix.diagonal (fun i => ((∏ m ∈ S, u m ^ degree w (Pi.single m 1) i : Bˣ) : B)) * g.val =
              Matrix.diagonal (fun i => ((∏ m ∈ S, u m ^ degree w (ψ (Pi.single m 1)) i : Bˣ) : B)) := by
            induction S using Finset.induction_on with
            | empty =>
              simp only [Finset.prod_empty, Units.val_one, Matrix.diagonal_one, Matrix.mul_one, g.inv_val]
            | @insert m S hm ih =>
              have hsplit (f : Fin r → Fin n → ℤ) :
                  Matrix.diagonal (fun i => ((∏ k ∈ insert m S, u k ^ f k i : Bˣ) : B)) =
                  Matrix.diagonal (fun i => ((u m ^ f m i : Bˣ) : B)) *
                  Matrix.diagonal (fun i => ((∏ k ∈ S, u k ^ f k i : Bˣ) : B)) := by
                ext p q; simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
                  Finset.prod_insert hm, Units.val_mul]
              rw [hsplit (fun k => degree w (Pi.single k 1)),
                  hsplit (fun k => degree w (ψ (Pi.single k 1))), ← ih]
              have hc := hconj_m m (u m)
              rw [show WY.pt (degree w (Pi.single m 1)) (u m) =
                    Matrix.diagonal (fun i => ((u m ^ degree w (Pi.single m 1) i : Bˣ) : B)) from rfl,
                  show WY.pt (degree w (ψ (Pi.single m 1))) (u m) =
                    Matrix.diagonal (fun i => ((u m ^ degree w (ψ (Pi.single m 1)) i : Bˣ) : B)) from rfl] at hc
              rw [← hc]; simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc g.val g.inv, g.val_inv, Matrix.one_mul]
          have hT_eq (u : SplitPoints r B) :
              TcV.T w u = Matrix.diagonal (fun i => ((∏ m : Fin r, u m ^ degree w (Pi.single m 1) i : Bˣ) : B)) := by
            ext p q; simp only [TcV.T, TcV.ev, Matrix.diagonal_apply]
            split_ifs
            · congr 1; refine Finset.prod_congr rfl fun m _ => ?_
              simp [degree, TcV.pair, Pi.single_apply]
            · rfl
          have hTinv_eq : ((T.t t)⁻¹).val = TcV.T w (fun m => (t m)⁻¹) := by
            have hmul : (T.t t).val * TcV.T w (fun m => (t m)⁻¹) = 1 := by
              rw [ht t]; ext p q; simp only [TcV.T, Matrix.diagonal_mul_diagonal,
                Matrix.diagonal_apply, Matrix.one_apply]
              split_ifs
              · rw [← Units.val_mul]; have : TcV.ev t (w p) * TcV.ev (fun m => (t m)⁻¹) (w p) = 1 := by
                  unfold TcV.ev; rw [← Finset.prod_mul_distrib]
                  exact Finset.prod_eq_one fun m _ => by rw [inv_zpow_u, mul_inv_cancel]
                rw [this, Units.val_one]
              · rfl
            have hinv_cancel : ((T.t t)⁻¹).val * (T.t t).val = 1 :=
              congrArg Units.val (inv_mul_cancel (T.t t))
            calc ((T.t t)⁻¹).val
              = ((T.t t)⁻¹).val * ((T.t t).val * TcV.T w (fun m => (t m)⁻¹)) := by rw [hmul, Matrix.mul_one]
              _ = (((T.t t)⁻¹).val * (T.t t).val) * TcV.T w (fun m => (t m)⁻¹) := by rw [Matrix.mul_assoc]
              _ = TcV.T w (fun m => (t m)⁻¹) := by rw [hinv_cancel, Matrix.one_mul]
          calc (T.t t).val * (g.val * Z * g.inv) * ((T.t t)⁻¹).val
            = (g.val * g.inv) * (T.t t).val * g.val * Z * g.inv * ((T.t t)⁻¹).val * (g.val * g.inv) := by
                rw [g.val_inv, Matrix.one_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = g.val * ((g.inv * (T.t t).val * g.val) * Z * (g.inv * ((T.t t)⁻¹).val * g.val)) * g.inv := by
                simp only [Matrix.mul_assoc]
            _ = g.val * (Matrix.diagonal (fun i => ((∏ m : Fin r, t m ^ degree w (ψ (Pi.single m 1)) i : Bˣ) : B)) * Z *
                  Matrix.diagonal (fun i => ((∏ m : Fin r, (t m)⁻¹ ^ degree w (ψ (Pi.single m 1)) i : Bˣ) : B))) * g.inv := by
                rw [ht t, hTinv_eq, hT_eq t, hT_eq (fun m => (t m)⁻¹),
                    hdiag_conj t Finset.univ, hdiag_conj (fun m => (t m)⁻¹) Finset.univ]
            _ = g.val * (((∏ m : Fin r, t m ^ TcV.pair a (ψ (Pi.single m 1)) : Bˣ) : B) • Z) * g.inv := by
                congr 2; ext p q
                simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]
                by_cases hpq : Z p q = 0
                · simp [hpq]
                · have hprod : (∏ m : Fin r, t m ^ degree w (ψ (Pi.single m 1)) p) *
                      (∏ m : Fin r, (t m)⁻¹ ^ degree w (ψ (Pi.single m 1)) q) =
                      ∏ m : Fin r, t m ^ TcV.pair a (ψ (Pi.single m 1)) := by
                    rw [← Finset.prod_mul_distrib]
                    refine Finset.prod_congr rfl fun m _ => ?_
                    rw [inv_zpow_u (t m), ← zpow_sub (t m), hwt_entry p q hpq (ψ (Pi.single m 1))]
                  have hv := congrArg Units.val hprod
                  have hmp (f : Fin r → Bˣ) : (∏ m : Fin r, f m : Bˣ).val = ∏ m : Fin r, (f m).val :=
                    map_prod (Units.coeHom B) f Finset.univ
                  rw [Units.val_mul, hmp, hmp, hmp] at hv
                  rw [hmp, hmp, show (∏ m : Fin r, (t m ^ degree w (ψ (Pi.single m 1)) p : Bˣ).val) * Z p q *
                        (∏ m : Fin r, ((t m)⁻¹ ^ degree w (ψ (Pi.single m 1)) q : Bˣ).val) =
                        ((∏ m : Fin r, (t m ^ degree w (ψ (Pi.single m 1)) p : Bˣ).val) *
                         (∏ m : Fin r, ((t m)⁻¹ ^ degree w (ψ (Pi.single m 1)) q : Bˣ).val)) * Z p q by ring,
                      hv]
                  change (∏ m : Fin r, (t m ^ TcV.pair a (ψ (Pi.single m 1)) : Bˣ).val) * Z p q = _
                  rw [← hmp]
            _ = (wtEval (fun m => TcV.pair a (ψ (Pi.single m 1))) t : B) • (g.val * Z * g.inv) := by
                rw [Matrix.mul_smul, Matrix.smul_mul]; rfl
        exact hT_ev t
    · simp
    · intro Z1 Z2 _ _ h1 h2; rw [mul_add, add_mul]; exact Submodule.add_mem _ h1 h2
    · intro c Z _ hZ; rw [Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ c hZ
  refine ⟨G.mul_mem (G.mul_mem hgG hx.1) (G.inv_mem hgG), ?_, ?_⟩
  · have he : (g * x * g⁻¹).val - 1 = g.val * (x.val - 1) * g.inv := by
      change g.val * x.val * g.inv - 1 = _
      rw [mul_sub, sub_mul, Matrix.mul_one, g.val_inv]
    rw [he]; exact hsupp _ hx.2.1
  · have he : ((g * x * g⁻¹)⁻¹).val - 1 = g.val * ((x⁻¹).val - 1) * g.inv := by
      have hinv : (g * x * g⁻¹)⁻¹ = g * x⁻¹ * g⁻¹ := by group
      rw [hinv]; change g.val * (x⁻¹).val * g.inv - 1 = _
      rw [mul_sub, sub_mul, Matrix.mul_one, g.val_inv]
    rw [he]; exact hsupp _ hx.2.2

lemma std_parabolic_classify (hm : Shape G w D) (hr : Reg D h) (hrefl : Refl D) (h2 : Two D)
    (huniq : ∀ d ∈ D, ∀ e ∈ D, (d.1 = e.1 ∨ d.2 = e.2) → d = e)
    (hno2 : ∀ d ∈ D, ∀ e ∈ D, e.1 ≠ (2 : ℤ) • d.1 ∧ e.2 ≠ (2 : ℤ) • d.2)
    {T : TorusChart r G} (ht : ∀ t, (T.t t).val = TcV.T w t)
    {Q : Subgroup (Matrix (Fin n) (Fin n) B)ˣ}
    (hQG : Q ≤ G) (hQc : ZClosed Q) (hBQ : parabSub G (degree w h) ≤ Q) :
    ∃ b0 : TcV.X r, Refines D b0 h ∧ Q = parabSub G (degree w b0) := by
  have hG := shape_geom hm
  let B0 := parabSub G (degree w h)
  let pos := D.filter fun d => 0 < TcV.pair d.1 h
  let S0 := pos.filter fun d => ∀ a ∈ pos, ∀ b ∈ pos, d.1 ≠ a.1 + b.1
  letI : DecidablePred (fun s : TcV.X r × TcV.X r => posStream T G (-s.1) ≤ Q) := Classical.decPred _
  let I := S0.filter fun s => posStream T G (-s.1) ≤ Q
  obtain ⟨b0, M, hMpos, hb0S⟩ := exists_cochar_on_simple hm hrefl h2 huniq hno2 hr I
  let P0 := parabSub G (degree w b0)
  let L0 := leviSub G (degree w b0)
  have hb0_val (s : TcV.X r × TcV.X r) (hs : s ∈ S0) :
      TcV.pair s.1 b0 = if s ∈ I then 0 else (M : ℤ) := hb0S s hs
  have hpos_b0_nn : ∀ d ∈ pos, 0 ≤ TcV.pair d.1 b0 := by
    intro d hd
    obtain ⟨c, hcS, _, hcd⟩ := pos_sum_simple hr hd
    have hsum : TcV.pair d.1 b0 = ∑ s ∈ S0, (c s : ℤ) * TcV.pair s.1 b0 := by
      have hlin : ∀ S : Finset (TcV.X r × TcV.X r),
          TcV.pair (∑ s ∈ S, (c s : ℤ) • s.1) b0 = ∑ s ∈ S, (c s : ℤ) * TcV.pair s.1 b0 := by
        intro S; induction S using Finset.induction_on with
        | empty => simp [TcV.pair]
        | @insert s S hs ih =>
          rw [Finset.sum_insert hs, Finset.sum_insert hs, pair_add_l, pair_smul_l, ih]
      convert hlin S0 using 2
    rw [hsum]
    refine Finset.sum_nonneg fun s hs => ?_
    rw [hb0_val s hs]
    split_ifs
    · simp
    · exact mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have href_b0h : Refines D b0 h := fun d hd hlt => by
    rcases lt_or_gt_of_ne (hr d hd) with hneg | hpos
    · exact hneg
    · exact absurd (hpos_b0_nn d (Finset.mem_filter.mpr ⟨hd, hpos⟩)) (not_le.mpr hlt)
  have hB0_le_P0 : B0 ≤ P0 := fun x hx => ⟨hx.1, (high_iff _ _).mp
    (RPar.transferHigh (TcV.gd G) hm.irr hm.closed (hm.co h) (hm.co b0)
      (RPar.Roots.negIncl hm href_b0h) ⟨x, hx.1, rfl⟩ ((high_iff _ _).mpr hx.2))⟩
  have hTB0 : T.t.range ≤ B0 := by
    rintro _ ⟨t, rfl⟩
    exact ⟨T.inside ⟨t, rfl⟩, fun i j hij => by
      rw [ht t, TcV.T, Matrix.diagonal_apply_ne _ fun eq => hij.ne (congrArg _ eq)]⟩
  have hTP0 : T.t.range ≤ P0 := hTB0.trans hB0_le_P0
  have hTQ : T.t.range ≤ Q := hTB0.trans hBQ
  have hP0_st : FL.stable T P0 := fun t x hx => by
    refine ⟨G.mul_mem (G.mul_mem (T.inside ⟨t, rfl⟩) hx.1) (G.inv_mem (T.inside ⟨t, rfl⟩)), fun i j hij => ?_⟩
    change ((T.t t).val * x.val * (T.t t).inv) i j = 0
    rw [show (T.t t).inv = (T.t t).val⁻¹ from (TcV.un_inv (T.t t)).symm, ht t]
    have hinv : (TcV.T w t)⁻¹ = TcV.T w (fun m => (t m)⁻¹) := by
      rw [Matrix.inv_eq_right_inv]; ext a b'; simp only [TcV.T, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs
      · rw [← Units.val_mul]; have : TcV.ev t (w a) * TcV.ev (fun m => (t m)⁻¹) (w a) = 1 := by
          unfold TcV.ev; rw [← Finset.prod_mul_distrib]
          exact Finset.prod_eq_one fun m _ => by rw [inv_zpow_u, mul_inv_cancel]
        rw [this, Units.val_one]
      · rfl
    rw [hinv, TcV.T, TcV.T, Matrix.mul_diagonal, Matrix.diagonal_mul, hx.2 i j hij]; simp
  -- Step 1: For every s ∈ I, reflection g_s ∈ L0 ⊓ Q
  have hrefl_I (s : TcV.X r × TcV.X r) (hsI : s ∈ I) :
      ∃ gs ∈ L0 ⊓ Q, WY.normal (TcV.pts G) gs.val ∧
        ∀ z c, gs.val * WY.pt (degree w z) c * gs.inv =
          WY.pt (degree w (z - TcV.pair s.1 z • s.2)) c := by
    have hsS : s ∈ S0 := (Finset.mem_filter.mp hsI).1
    have hsPos : s ∈ pos := (Finset.mem_filter.mp hsS).1
    have hsD : s ∈ D := (Finset.mem_filter.mp hsPos).1
    have hsNegQ : posStream T G (-s.1) ≤ Q := (Finset.mem_filter.mp hsI).2
    have hsb0 : TcV.pair s.1 b0 = 0 := by rw [hb0_val s hsS, if_pos hsI]
    obtain ⟨bs, Ms, hMs, hbsS⟩ := exists_cochar_on_simple hm hrefl h2 huniq hno2 hr {s}
    have hbs_val (u : TcV.X r × TcV.X r) (hu : u ∈ S0) :
        TcV.pair u.1 bs = if u = s then 0 else (Ms : ℤ) := by
      simpa using hbsS u hu
    let Ls := leviSub G (degree w bs)
    have hT_Ls : T.t.range ≤ Ls := by
      rintro _ ⟨t, rfl⟩
      exact ⟨T.inside ⟨t, rfl⟩, fun i j hij => by
        rw [ht t, TcV.T, Matrix.diagonal_apply_ne _ fun eq => hij (congrArg _ eq)]⟩
    have hLs_st : FL.stable T Ls := fun t x hx => by
      refine ⟨G.mul_mem (G.mul_mem (T.inside ⟨t, rfl⟩) hx.1) (G.inv_mem (T.inside ⟨t, rfl⟩)), fun i j hij => ?_⟩
      change ((T.t t).val * x.val * (T.t t).inv) i j = 0
      rw [show (T.t t).inv = (T.t t).val⁻¹ from (TcV.un_inv (T.t t)).symm, ht t]
      have hinv : (TcV.T w t)⁻¹ = TcV.T w (fun m => (t m)⁻¹) := by
        rw [Matrix.inv_eq_right_inv]; ext a b'; simp only [TcV.T, Matrix.diagonal_mul_diagonal,
          Matrix.diagonal_apply, Matrix.one_apply]
        split_ifs
        · rw [← Units.val_mul]; have : TcV.ev t (w a) * TcV.ev (fun m => (t m)⁻¹) (w a) = 1 := by
            unfold TcV.ev; rw [← Finset.prod_mul_distrib]
            exact Finset.prod_eq_one fun m _ => by rw [inv_zpow_u, mul_inv_cancel]
          rw [this, Units.val_one]
        · rfl
      rw [hinv, TcV.T, TcV.T, Matrix.mul_diagonal, Matrix.diagonal_mul, hx.2 i j hij]; simp
    have hLs_Q : Ls ≤ Q := by
      let part := PI.SS.partGroup (Ls ⊓ Q)
      have hLs_irred : ZIrreducible Ls := leviSub_irred hm bs
      have hLs_cl : ZClosed Ls := leviSub_closed hG.1 _
      have hpart_cl : ZClosed part := PI.SS.part_closed _ fun x hx =>
        ⟨hLs_cl x fun f hf => hx f fun y hy => hf y hy.1,
         hQc x fun f hf => hx f fun y hy => hf y hy.2⟩
      have hpart_irred : ZIrreducible part := InnerForms.irr_part _
      have hT_part : T.t.range ≤ part := fun x hx =>
        ⟨T.t.range, torus_irred T, le_inf hT_Ls hTQ, T.t.range.one_mem, hx⟩
      let TLs : TorusChart r Ls :=
        { t := T.t, inside := hT_Ls, injective := T.injective, regular := T.regular,
          inverse := T.inverse, maximal := fun g hg hc => T.maximal g hg.1 hc }
      have hle_part : Ls ≤ part := by
        apply FL.group_of_posStreams TLs hLs_irred hLs_cl
          (fun x (hx : x ∈ part) => (PI.SS.part_subset (Ls ⊓ Q) hx).1)
          hpart_irred hpart_cl hT_part
        intro a ha ho
        obtain ⟨Y, hYL, hYn, hYw⟩ := ho
        have hYG : Y ∈ FL.tangent G := (PinLines.tangent_bridge G Y).mp fun f hf =>
          (PinLines.tangent_bridge Ls Y).mpr hYL f fun x hx => hf x hx.1
        have hYwt : ∀ i j, Y i j ≠ 0 → w i - w j = a := (PinMatrix.weight_iff TLs.t ht a Y).mpr hYw
        obtain ⟨i, j, hij⟩ : ∃ i j : Fin n, Y i j ≠ 0 := by
          by_contra! h; exact hYn (Matrix.ext h)
        have hne : i ≠ j := fun he => by subst he; exact ha (by rw [← hYwt i i hij, sub_self])
        have hlie : WG.lie (TcV.pts G) Y := RPar.Roots.pinLie ((PinLines.pin_iff ht).mpr ⟨hYn, hYG, hYw⟩)
        obtain ⟨c', hc'⟩ := RPar.Roots.witness hm hlie hne hij
        have heq_a : w i - w j = a := hYwt i j hij
        rw [heq_a] at hc'
        have habs : TcV.pair a bs = 0 := by
          have hbd : degree w bs i = degree w bs j := by
            by_contra hne_d
            have h0 := (PinLines.tangent_bridge Ls Y).mpr hYL (X (true, i, j)) fun x hx => by
              simpa [Orbit4.point] using hx.2 i j hne_d
            exact hij (by simpa [Orbit4.jet, Orbit4.dir, Orbit4.base] using h0)
          rw [← heq_a, pair_sub_l]; exact sub_eq_zero.mpr hbd
        have ha_pm : a = s.1 ∨ a = -s.1 := by
          have hpos_eq (d : TcV.X r × TcV.X r) (hd : d ∈ pos) (hdb : TcV.pair d.1 bs = 0) :
              d.1 = s.1 := by
            obtain ⟨c, _, _, hcd⟩ := pos_sum_simple hr hd
            have hsum : TcV.pair d.1 bs = ∑ u ∈ S0, (c u : ℤ) * TcV.pair u.1 bs := by
              have hlin : ∀ S : Finset (TcV.X r × TcV.X r),
                  TcV.pair (∑ u ∈ S, (c u : ℤ) • u.1) bs = ∑ u ∈ S, (c u : ℤ) * TcV.pair u.1 bs := by
                intro S; induction S using Finset.induction_on with
                | empty => simp [TcV.pair]
                | @insert u S hu ih =>
                  rw [Finset.sum_insert hu, Finset.sum_insert hu, pair_add_l, pair_smul_l, ih]
              convert hlin S0 using 2
            rw [hdb] at hsum
            have hc0 : ∀ u ∈ S0, u ≠ s → c u = 0 := by
              intro u hu hus
              have hnn : ∀ v ∈ S0, 0 ≤ (c v : ℤ) * TcV.pair v.1 bs := fun v hv => by
                rw [hbs_val v hv]; split_ifs <;> positivity
              have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum.symm u hu
              rw [hbs_val u hu, if_neg hus] at hzero
              exact Nat.cast_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right (by omega))
            have heq : d.1 = (c s : ℤ) • s.1 := by
              rw [show d.1 = ∑ u ∈ S0, (c u : ℤ) • u.1 by convert hcd, Finset.sum_eq_single s]
              · intro u hu hus; simp [hc0 u hu hus]
              · intro h; exact absurd hsS h
            have hdD : d ∈ D := (Finset.mem_filter.mp hd).1
            have hcs_pos : 0 < c s := by
              by_contra! h0; rw [Nat.eq_zero_of_le_zero h0, Nat.cast_zero, zero_smul] at heq
              have := h2 d hdD; simp [heq, TcV.pair] at this
            have hlp := congrArg (fun x => TcV.pair x d.2) heq
            rw [pair_smul_l, h2 d hdD] at hlp
            have hcs12 : c s = 1 ∨ c s = 2 := by
              have hsd_ne : TcV.pair s.1 d.2 ≠ 0 := fun h0 => by rw [h0, mul_zero] at hlp; omega
              have hsd_pos : 0 < TcV.pair s.1 d.2 := by nlinarith
              have hle2 : c s ≤ 2 := by nlinarith
              omega
            rcases hcs12 with h1 | h2'
            · rw [h1, Nat.cast_one, one_smul] at heq; exact heq
            · rw [h2', Nat.cast_ofNat] at heq; exact absurd heq (hno2 s hsD d hdD).1
          rcases lt_or_gt_of_ne (hr (a, c') hc') with hneg | hpos
          · right
            have hneg_pos : (-a, -c') ∈ pos := Finset.mem_filter.mpr
              ⟨negative hrefl h2 hc', by dsimp only; rw [pneg]; exact neg_pos.mpr hneg⟩
            have := hpos_eq (-a, -c') hneg_pos (by dsimp only; rw [pneg, habs, neg_zero])
            exact neg_eq_iff_eq_neg.mp this
          · left; exact hpos_eq (a, c') (Finset.mem_filter.mpr ⟨hc', hpos⟩) habs
        have hps_le_Q : posStream TLs Ls a ≤ Q := by
          rcases ha_pm with rfl | rfl
          · have h1 : posStream TLs Ls s.1 ≤ posStream T G s.1 := fun x hx =>
              ⟨hx.1.1, hx.2.1, hx.2.2⟩
            exact h1.trans ((posStream_le_parab ht le_rfl (Finset.mem_filter.mp hsPos).2.le).trans hBQ)
          · have h1 : posStream TLs Ls (-s.1) ≤ posStream T G (-s.1) := fun x hx =>
              ⟨hx.1.1, hx.2.1, hx.2.2⟩
            exact h1.trans hsNegQ
        have hps_le_Ls : posStream TLs Ls a ≤ Ls := fun x hx => hx.1
        have hps_irred : ZIrreducible (posStream TLs Ls a) :=
          FL.posStream_irred (fun t x hx => hLs_st t x hx) ha
        exact fun x hx => ⟨posStream TLs Ls a, hps_irred, le_inf hps_le_Ls hps_le_Q,
          (posStream TLs Ls a).one_mem, hx⟩
      exact hle_part.trans fun x (hx : x ∈ part) => (PI.SS.part_subset (Ls ⊓ Q) hx).2
    obtain ⟨gs, hgsG, hgsN, hgsT⟩ := refl_in_norm hm hsD
    have hgs_Ls : gs ∈ Ls := by
      refine ⟨hgsG, fun i j hne => ?_⟩
      by_contra hij
      have hdeg (c : Bˣ) : c ^ degree w bs i = c ^ degree w bs j := by
        have hc : gs.val * WY.pt (degree w bs) c = WY.pt (degree w bs) c * gs.val := by
          have := congrArg (· * gs.val) (hgsT bs c)
          have hsb : TcV.pair s.1 bs = 0 := by rw [hbs_val s hsS, if_pos rfl]
          simpa [hsb, Matrix.mul_assoc, gs.inv_val, Matrix.mul_one] using this
        have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) B => M i j) hc
        simp only [WY.pt, Matrix.mul_diagonal, Matrix.diagonal_mul] at h1
        exact Units.ext (mul_right_cancel₀ hij (by simpa [mul_comm] using h1.symm))
      exact hne (zpow_unique hdeg)
    have hgs_L0 : gs ∈ L0 := by
      refine ⟨hgsG, fun i j hne => ?_⟩
      by_contra hij
      have hdeg (c : Bˣ) : c ^ degree w b0 i = c ^ degree w b0 j := by
        have hc : gs.val * WY.pt (degree w b0) c = WY.pt (degree w b0) c * gs.val := by
          have := congrArg (· * gs.val) (hgsT b0 c)
          simpa [hsb0, Matrix.mul_assoc, gs.inv_val, Matrix.mul_one] using this
        have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) B => M i j) hc
        simp only [WY.pt, Matrix.mul_diagonal, Matrix.diagonal_mul] at h1
        exact Units.ext (mul_right_cancel₀ hij (by simpa [mul_comm] using h1.symm))
      exact hne (zpow_unique hdeg)
    exact ⟨gs, ⟨hgs_L0, hLs_Q hgs_Ls⟩, hgsN, hgsT⟩
  -- Step 2: Every d ∈ pos with pair d.1 b0 = 0 has a reflection in L0 ⊓ Q
  have hrefl_pos (d : TcV.X r × TcV.X r) (hdPos : d ∈ pos) (hdb0 : TcV.pair d.1 b0 = 0) :
      ∃ gd ∈ L0 ⊓ Q, WY.normal (TcV.pts G) gd.val ∧
        ∀ z c, gd.val * WY.pt (degree w z) c * gd.inv =
          WY.pt (degree w (z - TcV.pair d.1 z • d.2)) c := by
    generalize hm_nat : (TcV.pair d.1 h).toNat = m
    induction m using Nat.strongRecOn generalizing d with
    | ind m ih =>
      have hdD := (Finset.mem_filter.mp hdPos).1
      have hdh := (Finset.mem_filter.mp hdPos).2
      obtain ⟨c, _, _, hcd⟩ := pos_sum_simple hr hdPos
      have hcd' : d.1 = ∑ s ∈ S0, (c s : ℤ) • s.1 := by convert hcd
      have hc0 : ∀ s ∈ S0, s ∉ I → c s = 0 := by
        intro s hs hsnI
        have hsum : TcV.pair d.1 b0 = ∑ u ∈ S0, (c u : ℤ) * TcV.pair u.1 b0 := by
          have hlin : ∀ S : Finset (TcV.X r × TcV.X r),
              TcV.pair (∑ u ∈ S, (c u : ℤ) • u.1) b0 = ∑ u ∈ S, (c u : ℤ) * TcV.pair u.1 b0 := by
            intro S; induction S using Finset.induction_on with
            | empty => simp [TcV.pair]
            | @insert u S hu ih' =>
              rw [Finset.sum_insert hu, Finset.sum_insert hu, pair_add_l, pair_smul_l, ih']
          convert hlin S0 using 2
        rw [hdb0] at hsum
        have hnn : ∀ u ∈ S0, 0 ≤ (c u : ℤ) * TcV.pair u.1 b0 := fun u hu => by
          rw [hb0_val u hu]; split_ifs <;> positivity
        have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum.symm s hs
        rw [hb0_val s hs, if_neg hsnI] at hzero
        exact Nat.cast_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right (by omega))
      have hex_s : ∃ s ∈ I, 0 < TcV.pair d.1 s.2 := by
        have hd0 : d.1 ≠ 0 := fun e0 => by have := h2 d hdD; simp [e0, TcV.pair] at this
        have hpos_ip : 0 < weylIP hm d.1 d.1 := weylIP_pos hm hd0
        have hlin : ∀ S : Finset (TcV.X r × TcV.X r),
            weylIP hm (∑ s ∈ S, (c s : ℤ) • s.1) d.1 =
            ∑ s ∈ S, (c s : ℝ) * weylIP hm s.1 d.1 := by
          intro S; induction S using Finset.induction_on with
          | empty => simp [weylIP, weylIP_R, dotProduct]
          | @insert s S hs ih' =>
            rw [Finset.sum_insert hs, Finset.sum_insert hs, weylIP_add_left,
              weylIP_zsmul_left, ih']; simp
        rw [show weylIP hm d.1 d.1 = ∑ s ∈ S0, (c s : ℝ) * weylIP hm s.1 d.1 by
          conv_lhs => arg 2; rw [hcd']
          exact hlin S0] at hpos_ip
        by_contra! hall
        have hle : ∑ s ∈ S0, (c s : ℝ) * weylIP hm s.1 d.1 ≤ 0 :=
          Finset.sum_nonpos fun s hs => by
            by_cases hsI : s ∈ I
            · have hsD : s ∈ D := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hsI).1).1).1
              have hpair := weylIP_pair hm hsD (h2 s hsD) d.1
              rw [weylIP_comm hm d.1 s.1] at hpair
              have hnp : (TcV.pair d.1 s.2 : ℝ) ≤ 0 := Int.cast_nonpos.mpr (hall s hsI)
              have hs0 : s.1 ≠ 0 := fun e0 => by have := h2 s hsD; simp [e0, TcV.pair] at this
              have hip_np : weylIP hm s.1 d.1 ≤ 0 := by nlinarith [weylIP_pos hm hs0]
              exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hip_np
            · simp [hc0 s hs hsI]
        linarith
      obtain ⟨s, hsI, hk_pos⟩ := hex_s
      obtain ⟨gs, hgs, hgsN, hgsT⟩ := hrefl_I s hsI
      by_cases hds : d = s
      · subst hds; exact ⟨gs, hgs, hgsN, hgsT⟩
      · have hsS : s ∈ S0 := (Finset.mem_filter.mp hsI).1
        have hsPos : s ∈ pos := (Finset.mem_filter.mp hsS).1
        have hsD : s ∈ D := (Finset.mem_filter.mp hsPos).1
        have hsh : 0 < TcV.pair s.1 h := (Finset.mem_filter.mp hsPos).2
        have hsb0 : TcV.pair s.1 b0 = 0 := by rw [hb0_val s hsS, if_pos hsI]
        let d' : TcV.X r × TcV.X r :=
          (d.1 - TcV.pair d.1 s.2 • s.1, d.2 - TcV.pair s.1 d.2 • s.2)
        have hd'D : d' ∈ D := hrefl s hsD d hdD
        have hd'h : 0 < TcV.pair d'.1 h :=
          simple_refl_pos (b := 0) (t := h) (d := s) (a := d)
            hm hrefl h2 huniq hno2 hr hsD (by simp [TcV.pair]) hsh
            (fun u huD _ hut v hvD _ hvt =>
              (Finset.mem_filter.mp hsS).2 u (Finset.mem_filter.mpr ⟨huD, hut⟩)
                v (Finset.mem_filter.mpr ⟨hvD, hvt⟩))
            hdD (by simp [TcV.pair]) hdh hds
        have hd'b0 : TcV.pair d'.1 b0 = 0 := by
          simp only [d', pair_sub_l, pair_smul_l, hdb0, hsb0]; ring
        have hd'_lt : (TcV.pair d'.1 h).toNat < m := by
          have : TcV.pair d'.1 h = TcV.pair d.1 h - TcV.pair d.1 s.2 * TcV.pair s.1 h := by
            simp only [d', pair_sub_l, pair_smul_l]
          have hpos_m : 0 < TcV.pair d.1 s.2 * TcV.pair s.1 h := mul_pos hk_pos hsh
          omega
        obtain ⟨gd', hgd', hgd'N, hgd'T⟩ :=
          ih _ hd'_lt d' (Finset.mem_filter.mpr ⟨hd'D, hd'h⟩) hd'b0 rfl
        have hinvN : WY.normal (TcV.pts G) gs⁻¹.val := by
          rw [show gs⁻¹.val = gs.val⁻¹ from (TcV.un_inv gs).symm]
          exact (TcV.gd G).norm_inv hgsN
        refine ⟨gs * gd' * gs⁻¹, (L0 ⊓ Q).mul_mem ((L0 ⊓ Q).mul_mem hgs hgd') ((L0 ⊓ Q).inv_mem hgs),
          (TcV.gd G).norm_mul ((TcV.gd G).norm_mul hgsN hgd'N) hinvN, fun z c => ?_⟩
        have hgs_invT (u : TcV.X r) (c' : Bˣ) :
            gs⁻¹.val * WY.pt (degree w u) c' * gs⁻¹.inv =
            WY.pt (degree w (u - TcV.pair s.1 u • s.2)) c' := by
          have h1 := hgsT (u - TcV.pair s.1 u • s.2) c'
          have hinv_co : (u - TcV.pair s.1 u • s.2) -
              TcV.pair s.1 (u - TcV.pair s.1 u • s.2) • s.2 = u := by
            simp only [pair_sub_r, pair_smul_r, h2 s hsD]; module
          rw [hinv_co] at h1
          change gs.inv * WY.pt (degree w u) c' * gs.val = _
          rw [← h1, show gs.inv = gs.val⁻¹ from (TcV.un_inv gs).symm,
            Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul _
              ((Matrix.isUnit_iff_isUnit_det _).mp gs.isUnit),
            Matrix.mul_one, Matrix.nonsing_inv_mul_cancel_left _ _
              ((Matrix.isUnit_iff_isUnit_det _).mp gs.isUnit)]
        have hinv_prod : (gs * gd' * gs⁻¹).inv = gs.val * gd'.inv * gs.inv :=
          congrArg Units.val (show (gs * gd' * gs⁻¹)⁻¹ = gs * gd'⁻¹ * gs⁻¹ by group)
        change (gs.val * gd'.val * gs.inv) * WY.pt (degree w z) c * (gs * gd' * gs⁻¹).inv = _
        rw [hinv_prod,
          show (gs.val * gd'.val * gs.inv) * WY.pt (degree w z) c * (gs.val * gd'.inv * gs.inv) =
            gs.val * (gd'.val * (gs⁻¹.val * WY.pt (degree w z) c * gs⁻¹.inv) * gd'.inv) * gs.inv by
              change _ = gs.val * (gd'.val * (gs.inv * WY.pt (degree w z) c * gs.val) * gd'.inv) * gs.inv
              simp only [Matrix.mul_assoc],
          hgs_invT, hgd'T, hgsT]
        congr 2
        simp only [d', pair_sub_l, pair_sub_r, pair_smul_l, pair_smul_r, h2 s hsD]
        module
  -- Step 3: P0 ≤ Q via FL.group_of_posStreams!
  have hP0_le_Q : P0 ≤ Q := by
    let part := PI.SS.partGroup (P0 ⊓ Q)
    have hP0_irred : ZIrreducible P0 := parabSub_irred hm b0
    have hP0_cl : ZClosed P0 := parabSub_closed hG.1 _
    have hpart_cl : ZClosed part := PI.SS.part_closed _ fun x hx =>
      ⟨hP0_cl x fun f hf => hx f fun y hy => hf y hy.1,
       hQc x fun f hf => hx f fun y hy => hf y hy.2⟩
    have hpart_irred : ZIrreducible part := InnerForms.irr_part _
    have hT_part : T.t.range ≤ part := fun x hx =>
      ⟨T.t.range, torus_irred T, le_inf hTP0 hTQ, T.t.range.one_mem, hx⟩
    let TP0 : TorusChart r P0 :=
      { t := T.t, inside := hTP0, injective := T.injective, regular := T.regular,
        inverse := T.inverse, maximal := fun g hg hc => T.maximal g hg.1 hc }
    have hle_part : P0 ≤ part := by
      apply FL.group_of_posStreams TP0 hP0_irred hP0_cl
        (fun x (hx : x ∈ part) => (PI.SS.part_subset (P0 ⊓ Q) hx).1)
        hpart_irred hpart_cl hT_part
      intro a ha ho
      obtain ⟨Y, hYP, hYn, hYw⟩ := ho
      have hYG : Y ∈ FL.tangent G := (PinLines.tangent_bridge G Y).mp fun f hf =>
        (PinLines.tangent_bridge P0 Y).mpr hYP f fun x hx => hf x hx.1
      have hYwt : ∀ i j, Y i j ≠ 0 → w i - w j = a := (PinMatrix.weight_iff TP0.t ht a Y).mpr hYw
      obtain ⟨i, j, hij⟩ : ∃ i j : Fin n, Y i j ≠ 0 := by
        by_contra! h; exact hYn (Matrix.ext h)
      have hne : i ≠ j := fun he => by subst he; exact ha (by rw [← hYwt i i hij, sub_self])
      have hlie : WG.lie (TcV.pts G) Y := RPar.Roots.pinLie ((PinLines.pin_iff ht).mpr ⟨hYn, hYG, hYw⟩)
      obtain ⟨c', hc'⟩ := RPar.Roots.witness hm hlie hne hij
      have heq_a : w i - w j = a := hYwt i j hij
      rw [heq_a] at hc'
      have hab0_nn : 0 ≤ TcV.pair a b0 := by
        by_contra! hlt
        have hlt' : degree w b0 i < degree w b0 j := by
          rw [← heq_a, pair_sub_l] at hlt; simp [degree]; omega
        have h0 := (PinLines.tangent_bridge P0 Y).mpr hYP (X (true, i, j)) fun x hx => by
          simpa [Orbit4.point] using hx.2 i j hlt'
        exact hij (by simpa [Orbit4.jet, Orbit4.dir, Orbit4.base] using h0)
      have hps_Q : posStream TP0 P0 a ≤ Q := by
        rcases lt_or_gt_of_ne (hr (a, c') hc') with hneg | hpos
        · have hab0 : TcV.pair a b0 = 0 := by
            by_contra hne0
            have hpos_b : 0 < TcV.pair a b0 := lt_of_le_of_ne hab0_nn (Ne.symm hne0)
            have htp := href_b0h.pos hrefl h2 (d := (a, c')) hc' hpos_b
            change 0 < TcV.pair a h at htp; change TcV.pair a h < 0 at hneg; omega
          have hnaPos : (-a, -c') ∈ pos := Finset.mem_filter.mpr
            ⟨negative hrefl h2 hc', by change 0 < TcV.pair (-a) h; rw [pneg]; change TcV.pair a h < 0 at hneg; omega⟩
          obtain ⟨gd, hgd, _, hgdT⟩ := hrefl_pos (-a, -c') hnaPos (by dsimp only; rw [pneg, hab0, neg_zero])
          intro x hx
          let refD : TcV.X r → TcV.X r := fun z => z - TcV.pair (-a) z • (-c')
          have h2ac : TcV.pair a c' = 2 := h2 (a, c') hc'
          have h2neg : TcV.pair (-a) (-c') = 2 := by
            rw [pneg, show TcV.pair a (-c') = -TcV.pair a c' by
              rw [← neg_one_zsmul c', pair_smul_r, neg_one_mul], h2ac, neg_neg]
          have href_inv : ∀ z, refD (refD z) = z := fun z => by
            simp only [refD, pair_sub_r, pair_smul_r, h2neg]; module
          have hconj_x : gd⁻¹ * x * gd ∈ posStream T G (-a) := by
            have hinv_co : ∀ z c, gd⁻¹.val * WY.pt (degree w z) c * gd⁻¹.inv = WY.pt (degree w (refD z)) c := by
              intro z c
              have h1 := hgdT (refD z) c
              have h1' : gd.val * WY.pt (degree w (refD z)) c * gd.inv = WY.pt (degree w z) c := by
                have heq : refD z - TcV.pair (-a) (refD z) • (-c') = z := href_inv z
                rwa [heq] at h1
              change gd.inv * WY.pt (degree w z) c * gd.val = _
              rw [← h1', show gd.inv = gd.val⁻¹ from (TcV.un_inv gd).symm,
                Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul _
                  ((Matrix.isUnit_iff_isUnit_det _).mp gd.isUnit),
                Matrix.mul_one, Matrix.nonsing_inv_mul_cancel_left _ _
                  ((Matrix.isUnit_iff_isUnit_det _).mp gd.isUnit)]
            exact posStream_conj_by_normal hm ht (G.inv_mem hgd.1.1) hinv_co
              (fun x y => by simp only [refD, pair_add_r, add_smul]; module)
              (fun k x => by simp only [refD, pair_smul_r, mul_smul]; module)
              href_inv
              (fun x y => by simp only [refD, pair_add_r, add_smul]; module)
              (fun k x => by simp only [refD, pair_smul_r, mul_smul]; module)
              a (-a)
              (fun z => by
                simp only [refD, pair_sub_r, pair_smul_r, pneg,
                  show TcV.pair a (-c') = -2 by rw [← neg_one_zsmul c', pair_smul_r, h2ac]; ring]
                ring)
              ⟨hx.1.1, hx.2.1, hx.2.2⟩
          have hna_Q : gd⁻¹ * x * gd ∈ Q :=
            hBQ (posStream_le_parab ht le_rfl (by rw [pneg]; change TcV.pair a h < 0 at hneg; omega) hconj_x)
          have hback := Q.mul_mem (Q.mul_mem hgd.2 hna_Q) (Q.inv_mem hgd.2)
          simpa [mul_assoc] using hback
        · exact (show posStream TP0 P0 a ≤ posStream T G a from fun x hx =>
            ⟨hx.1.1, hx.2.1, hx.2.2⟩).trans
              ((posStream_le_parab ht le_rfl hpos.le).trans hBQ)
      have hps_irred : ZIrreducible (posStream TP0 P0 a) :=
        FL.posStream_irred (fun t x hx => hP0_st t x hx) ha
      exact fun x hx => ⟨posStream TP0 P0 a, hps_irred, le_inf (fun _ hy => hy.1) hps_Q,
        (posStream TP0 P0 a).one_mem, hx⟩
    exact hle_part.trans fun x (hx : x ∈ part) => (PI.SS.part_subset (P0 ⊓ Q) hx).2
  -- Step 4: Q ≤ P0 via WG.bruhat + induction on l(z) + 6-line WN.normal_high base case!
  have hQ_le_P0 : Q ≤ P0 := by
    have hnorm_in_P0 (z : (Matrix (Fin n) (Fin n) B)ˣ)
        (hzQ : z ∈ Q) (hzN : WY.normal (TcV.pts G) z.val) : z ∈ P0 := by
      let lenOf (u : (Matrix (Fin n) (Fin n) B)ˣ) (huN : WY.normal (TcV.pts G) u.val) : ℕ :=
        (pos.filter fun d => TcV.pair d.1 (normal_co_X hm (by
          rw [show u⁻¹.val = u.val⁻¹ from (TcV.un_inv u).symm]
          exact (TcV.gd G).norm_inv huN) h).choose < 0).card
      generalize hl : lenOf z hzN = l
      induction l using Nat.strongRecOn generalizing z with
      | ind l ih =>
        have hinvN' : WY.normal (TcV.pts G) z⁻¹.val := by
          rw [show z⁻¹.val = z.val⁻¹ from (TcV.un_inv z).symm]
          exact (TcV.gd G).norm_inv hzN
        let ψz (u : TcV.X r) : TcV.X r := (normal_co_X hm hinvN' u).choose
        have hψz (u : TcV.X r) (c : Bˣ) :
            z.inv * WY.pt (degree w u) c * z.val = WY.pt (degree w (ψz u)) c :=
          (normal_co_X hm hinvN' u).choose_spec c
        let φz (u : TcV.X r) : TcV.X r := (normal_co_X hm hzN u).choose
        have hφz (u : TcV.X r) (c : Bˣ) :
            z.val * WY.pt (degree w u) c * z.inv = WY.pt (degree w (φz u)) c :=
          (normal_co_X hm hzN u).choose_spec c
        have hφψ (u : TcV.X r) : φz (ψz u) = u := deg_eq_of_pt_eq hm fun c => by
          rw [← hφz (ψz u) c, ← hψz u c]
          simp only [Matrix.mul_assoc, z.val_inv, Matrix.mul_one]
          rw [← Matrix.mul_assoc z.val z.inv, z.val_inv, Matrix.one_mul]
        have hψφ (u : TcV.X r) : ψz (φz u) = u := deg_eq_of_pt_eq hm fun c => by
          rw [← hψz (φz u) c, ← hφz u c]
          simp only [Matrix.mul_assoc, z.inv_val, Matrix.mul_one]
          rw [← Matrix.mul_assoc z.inv z.val, z.inv_val, Matrix.one_mul]
        have hreg_ψ : Reg D (ψz h) := fun d hd => by
          obtain ⟨d', hd', hd'p⟩ := normal_map_root hm hzN hφz hd
          have := hd'p (ψz h); rw [hφψ] at this; rw [← this]; exact hr d' hd'
        by_cases hl0 : l = 0
        · -- Base case: 6-line WN.normal_high proof!
          have hall_pos : ∀ d ∈ pos, 0 < TcV.pair d.1 (ψz h) := by
            intro d hd
            have hcard0 : (pos.filter fun d => TcV.pair d.1 (ψz h) < 0).card = 0 := by
              rw [← hl0, ← hl]
            by_contra! hle
            have hlt : TcV.pair d.1 (ψz h) < 0 := lt_of_le_of_ne hle (hreg_ψ d (Finset.mem_filter.mp hd).1)
            have hne : (pos.filter fun d => TcV.pair d.1 (ψz h) < 0).Nonempty :=
              ⟨d, Finset.mem_filter.mpr ⟨hd, hlt⟩⟩
            exact (Finset.card_pos.mpr hne).ne' hcard0
          have href1 : Refines D h (ψz h) := fun d hd hlt => by
            have := hall_pos (-d.1, -d.2) (Finset.mem_filter.mpr ⟨negative hrefl h2 hd, by rw [pneg]; omega⟩)
            rw [pneg] at this; omega
          have href2 : Refines D (ψz h) h := fun d hd hlt => by
            rcases lt_or_gt_of_ne (hr d hd) with hneg | hpos
            · exact hneg
            · linarith [hall_pos d (Finset.mem_filter.mpr ⟨hd, hpos⟩)]
          have hzB0_conj : ∀ q ∈ B0, z * q * z⁻¹ ∈ B0 := fun q hq => by
            refine ⟨G.mul_mem (G.mul_mem (hQG hzQ) hq.1) (G.inv_mem (hQG hzQ)), ?_⟩
            have hq_ψ : WN.High (degree w (ψz h)) 0 q.val :=
              RPar.transferHigh (TcV.gd G) hm.irr hm.closed (hm.co h) (hm.co (ψz h))
                (RPar.Roots.negIncl hm href2) ⟨q, hq.1, rfl⟩ ((high_iff _ _).mpr hq.2)
            have hdetz : IsUnit z.val.det := (Matrix.isUnit_iff_isUnit_det _).mp z.isUnit
            have hdetzi : IsUnit z.val⁻¹.det := by
              have h1 : z.val * z.val⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdetz
              exact isUnit_iff_exists_inv.mpr ⟨z.val.det, by
                rw [mul_comm, ← Matrix.det_mul, h1, Matrix.det_one]⟩
            have hAd := WC.high_conj (z := z.val⁻¹) hdetzi
              (fun c => by
                rw [Matrix.nonsing_inv_nonsing_inv _ hdetz,
                  show z.val⁻¹ = z.inv from TcV.un_inv z]
                exact hψz h c)
              hq_ψ
            rw [Matrix.nonsing_inv_nonsing_inv _ hdetz] at hAd
            exact (high_iff _ _).mp (by rwa [show z.val⁻¹ = z.inv from TcV.un_inv z] at hAd)
          let e := degree w h
          let leftM : Fin n × Fin n → WG.P B n := fun ij =>
            ∑ k : Fin n, C (z.val ij.1 k) * X (k, ij.2)
          let f1 : WG.P B n := WN.cellPoly e (1 : Matrix (Fin n) (Fin n) B)
          let f2 : WG.P B n := bind₁ leftM f1
          have hfe1 (x : Matrix (Fin n) (Fin n) B) : eval (WG.coords x) f1 = WN.minor e x := by
            rw [WN.cellPoly_eval, one_mul]; rfl
          have hfe2 (x : Matrix (Fin n) (Fin n) B) : eval (WG.coords x) f2 = WN.minor e (z.val * x) := by
            rw [ev_bind₁]
            have : (fun ij => eval (WG.coords x) (leftM ij)) = WG.coords (z.val * x) := by
              funext ⟨i, j⟩; simp [leftM, WG.coords, Matrix.mul_apply]
            rw [this, hfe1]
          obtain ⟨y, hyG, hy1, hy2⟩ : ∃ y ∈ TcV.pts G, WN.minor e y ≠ 0 ∧ WN.minor e (z.val * y) ≠ 0 := by
            by_contra! hall
            have hvan : WG.zero (TcV.pts G) (f1 * f2) := fun x hx => by
              rw [map_mul, hfe1, hfe2]
              by_cases h1 : WN.minor e x = 0
              · rw [h1, zero_mul]
              · rw [hall x hx h1, mul_zero]
            rcases hm.irr f1 f2 hvan with hf1 | hf2
            · have := hf1 1 ⟨1, G.one_mem, rfl⟩; rw [hfe1, WN.minor_one] at this; exact one_ne_zero this
            · have := hf2 z.inv ⟨z⁻¹, G.inv_mem (hQG hzQ), rfl⟩; rw [hfe2, z.val_inv, WN.minor_one] at this
              exact one_ne_zero this
          obtain ⟨gy, hgyG, rfl⟩ := hyG
          have hzyG : z.val * gy.val ∈ TcV.pts G := ⟨z * gy, G.mul_mem (hQG hzQ) hgyG, rfl⟩
          obtain ⟨q1, u1, hq1H, hu1L, hq1u1, hq1u, _, hq1P, _⟩ :=
            WN.big_cell (TcV.gd G) (hm.co h) gy.val (WG.rational_point ⟨gy, hgyG, rfl⟩)
              gy.isUnit (WN.minor_ne.mp hy1)
          obtain ⟨q2, u2, hq2H, hu2L, hq2u2, hq2u, _, hq2P, _⟩ :=
            WN.big_cell (TcV.gd G) (hm.co h) (z.val * gy.val) (WG.rational_point hzyG)
              (z * gy).isUnit (WN.minor_ne.mp hy2)
          obtain ⟨gq1, hgq1G, rfl⟩ := hm.closed q1 hq1u hq1P
          obtain ⟨gq2, hgq2G, rfl⟩ := hm.closed q2 hq2u hq2P
          have hq1B0 : gq1 ∈ B0 := ⟨hgq1G, (high_iff _ _).mp hq1H⟩
          have hq2B0 : gq2 ∈ B0 := ⟨hgq2G, (high_iff _ _).mp hq2H⟩
          have hqB0 : (z * gq1 * z⁻¹) * gq2⁻¹ ∈ B0 :=
            B0.mul_mem (hzB0_conj gq1 hq1B0) (B0.inv_mem hq2B0)
          have hqH : WN.High e 0 (((z * gq1 * z⁻¹) * gq2⁻¹).val) := (high_iff _ _).mpr hqB0.2
          have huL : WN.Lower e (u2 * u1⁻¹) := hu2L.mul hu1L.inv
          have hdet_u1 : IsUnit u1.det := by
            rw [← hq1u1, Matrix.det_mul]
            exact ((Matrix.isUnit_iff_isUnit_det _).mp gq1.isUnit).mul
              ((Matrix.isUnit_iff_isUnit_det _).mp gy.isUnit)
          have hdet_q2 : IsUnit gq2.val.det := (Matrix.isUnit_iff_isUnit_det _).mp gq2.isUnit
          have hz_fac : z.val = ((z * gq1 * z⁻¹) * gq2⁻¹).val * (u2 * u1⁻¹) := by
            have he1 : gq1.val * gy.val = u1 := hq1u1
            have he2 : gq2.val * (z.val * gy.val) = u2 := hq2u2
            change z.val = (z.val * gq1.val * z.inv * gq2.inv) * (u2 * u1⁻¹)
            rw [← he2, ← he1, show gq2.inv = gq2.val⁻¹ from (TcV.un_inv gq2).symm,
              show z.inv = z.val⁻¹ from (TcV.un_inv z).symm]
            have hdetz : IsUnit z.val.det := (Matrix.isUnit_iff_isUnit_det _).mp z.isUnit
            have hdetq1 : IsUnit gq1.val.det := (Matrix.isUnit_iff_isUnit_det _).mp gq1.isUnit
            have hdety : IsUnit gy.val.det := (Matrix.isUnit_iff_isUnit_det _).mp gy.isUnit
            rw [Matrix.mul_inv_rev,
              show z.val * gq1.val * z.val⁻¹ * gq2.val⁻¹ * (gq2.val * (z.val * gy.val) * (gy.val⁻¹ * gq1.val⁻¹)) =
                z.val * gq1.val * (z.val⁻¹ * ((gq2.val⁻¹ * gq2.val) * (z.val * (gy.val * gy.val⁻¹)))) * gq1.val⁻¹ by
                  simp only [Matrix.mul_assoc],
              Matrix.nonsing_inv_mul _ hdet_q2, Matrix.one_mul,
              Matrix.mul_nonsing_inv _ hdety, Matrix.mul_one,
              Matrix.nonsing_inv_mul _ hdetz, Matrix.mul_one,
              Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdetq1, Matrix.mul_one]
          have hminor_ne : WN.minor e z.val ≠ 0 := by
            rw [hz_fac, hqH.minor_mul, huL.minor_eq_one, mul_one]
            exact hqH.minor_unit ((Matrix.isUnit_iff_isUnit_det _).mpr
              ((Matrix.isUnit_iff_isUnit_det _).mp ((z * gq1 * z⁻¹) * gq2⁻¹).isUnit))
          have hzH : WN.High e 0 z.val := WN.normal_high (TcV.gd G) (hm.co h) hzN hminor_ne
          exact hB0_le_P0 ⟨hQG hzQ, (high_iff _ _).mp hzH⟩
        · -- Step: l > 0 ⇒ find s ∈ S0 with pair s.1 (ψz h) < 0, hence s ∈ I!
          have hne_neg : (pos.filter fun d => TcV.pair d.1 (ψz h) < 0).Nonempty :=
            Finset.card_pos.mp (by rw [show (pos.filter fun d => TcV.pair d.1 (ψz h) < 0).card = l from hl]; omega)
          obtain ⟨d0, hd0f⟩ := hne_neg
          have hd0pos := (Finset.mem_filter.mp hd0f).1
          have hd0neg := (Finset.mem_filter.mp hd0f).2
          obtain ⟨c, _, _, hcd0⟩ := pos_sum_simple hr hd0pos
          have hcd0' : d0.1 = ∑ s ∈ S0, (c s : ℤ) • s.1 := by convert hcd0
          have hex_s : ∃ s ∈ S0, TcV.pair s.1 (ψz h) < 0 := by
            by_contra! hall
            have hlin : ∀ S : Finset (TcV.X r × TcV.X r),
                TcV.pair (∑ s ∈ S, (c s : ℤ) • s.1) (ψz h) =
                ∑ s ∈ S, (c s : ℤ) * TcV.pair s.1 (ψz h) := by
              intro S; induction S using Finset.induction_on with
              | empty => simp [TcV.pair]
              | @insert s S hs ih' =>
                rw [Finset.sum_insert hs, Finset.sum_insert hs, pair_add_l, pair_smul_l, ih']
            have hsum : TcV.pair d0.1 (ψz h) = ∑ s ∈ S0, (c s : ℤ) * TcV.pair s.1 (ψz h) := by
              rw [hcd0']; exact hlin S0
            have hnn : 0 ≤ ∑ s ∈ S0, (c s : ℤ) * TcV.pair s.1 (ψz h) :=
              Finset.sum_nonneg fun s hs => mul_nonneg (Int.natCast_nonneg _) (hall s hs)
            omega
          obtain ⟨s, hsS, hs_neg⟩ := hex_s
          have hsPos : s ∈ pos := (Finset.mem_filter.mp hsS).1
          have hsD : s ∈ D := (Finset.mem_filter.mp hsPos).1
          obtain ⟨s', hs'D, hs'p⟩ := normal_map_root hm hzN hφz hsD
          have hs'p' (u : TcV.X r) : TcV.pair s'.1 u = TcV.pair s.1 (ψz u) := by
            have := hs'p (ψz u); rwa [hφψ] at this
          have hs'_neg : TcV.pair s'.1 h < 0 := by
            rw [hs'p' h]; exact hs_neg
          have hneg_s'_Q : posStream T G (-s'.1) ≤ Q :=
            (posStream_le_parab ht le_rfl (by rw [pneg]; omega)).trans hBQ
          have hneg_s_Q : posStream T G (-s.1) ≤ Q := fun x hx => by
            have hpt_add (u v : TcV.X r) (c : Bˣ) :
                WY.pt (degree w (u + v)) c = WY.pt (degree w u) c * WY.pt (degree w v) c := by
              ext i j; simp only [WY.pt, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
                degree, pair_add_r, zpow_add c, Units.val_mul]
            have hpt_smul (k : ℤ) (u : TcV.X r) (c : Bˣ) :
                WY.pt (degree w (k • u)) c = WY.pt (degree w u) (c ^ k) := by
              ext i j; simp only [WY.pt, Matrix.diagonal_apply, degree, pair_smul_r,
                ← RPar.Roots.tzpm c]
            have hz_x : z * x * z⁻¹ ∈ posStream T G (-s'.1) :=
              posStream_conj_by_normal hm ht (hQG hzQ) hφz
                (fun u v => deg_eq_of_pt_eq hm fun c => by
                  rw [← hφz (u + v) c, hpt_add,
                    show z.val * (WY.pt (degree w u) c * WY.pt (degree w v) c) * z.inv =
                      (z.val * WY.pt (degree w u) c * z.inv) * (z.val * WY.pt (degree w v) c * z.inv) by
                        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc z.inv z.val, z.inv_val, Matrix.one_mul],
                    hφz u c, hφz v c, ← hpt_add])
                (fun k u => deg_eq_of_pt_eq hm fun c => by
                  rw [← hφz (k • u) c, hpt_smul, hφz u (c ^ k), ← hpt_smul])
                hφψ
                (fun u v => deg_eq_of_pt_eq hm fun c => by
                  rw [← hψz (u + v) c, hpt_add,
                    show z.inv * (WY.pt (degree w u) c * WY.pt (degree w v) c) * z.val =
                      (z.inv * WY.pt (degree w u) c * z.val) * (z.inv * WY.pt (degree w v) c * z.val) by
                        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc z.val z.inv, z.val_inv, Matrix.one_mul],
                    hψz u c, hψz v c, ← hpt_add])
                (fun k u => deg_eq_of_pt_eq hm fun c => by
                  rw [← hψz (k • u) c, hpt_smul, hψz u (c ^ k), ← hpt_smul])
                (-s.1) (-s'.1)
                (fun u => by simp only [pneg, hs'p' u])
                hx
            have := Q.mul_mem (Q.mul_mem (Q.inv_mem hzQ) (hneg_s'_Q hz_x)) hzQ
            simpa [mul_assoc] using this
          have hsI : s ∈ I := Finset.mem_filter.mpr ⟨hsS, hneg_s_Q⟩
          obtain ⟨gs, hgs, hgsN, hgsT⟩ := hrefl_I s hsI
          have hzg_Q : z * gs ∈ Q := Q.mul_mem hzQ hgs.2
          have hzg_N : WY.normal (TcV.pts G) (z * gs).val := (TcV.gd G).norm_mul hzN hgsN
          have hlt : lenOf (z * gs) hzg_N < l := by
            rw [← hl]
            let refS : TcV.X r → TcV.X r := fun u => u - TcV.pair s.1 u • s.2
            have hψ_zg :
                (normal_co_X hm (by
                  rw [show (z * gs)⁻¹.val = (z * gs).val⁻¹ from (TcV.un_inv (z * gs)).symm]
                  exact (TcV.gd G).norm_inv hzg_N) h).choose = refS (ψz h) :=
              deg_eq_of_pt_eq hm fun c => by
                have h1 := (normal_co_X hm (by
                  rw [show (z * gs)⁻¹.val = (z * gs).val⁻¹ from (TcV.un_inv (z * gs)).symm]
                  exact (TcV.gd G).norm_inv hzg_N) h).choose_spec c
                have hgs_invT (v : TcV.X r) :
                    gs.inv * WY.pt (degree w v) c * gs.val = WY.pt (degree w (refS v)) c := by
                  have h2' := hgsT (refS v) c
                  have hinv_co : refS (refS v) = v := by
                    simp only [refS, pair_sub_r, pair_smul_r, h2 s hsD]; module
                  change gs.val * WY.pt (degree w (refS v)) c * gs.inv =
                    WY.pt (degree w (refS (refS v))) c at h2'
                  rw [hinv_co] at h2'
                  rw [← h2', show gs.inv = gs.val⁻¹ from (TcV.un_inv gs).symm,
                    Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul _
                      ((Matrix.isUnit_iff_isUnit_det _).mp gs.isUnit),
                    Matrix.mul_one, Matrix.nonsing_inv_mul_cancel_left _ _
                      ((Matrix.isUnit_iff_isUnit_det _).mp gs.isUnit)]
                rw [← h1, ← hgs_invT (ψz h), ← hψz h c]
                have hinv_p : (z * gs)⁻¹.inv = z.val * gs.val := rfl
                have hinv_v : (z * gs)⁻¹.val = gs.inv * z.inv :=
                  congrArg Units.val (show (z * gs)⁻¹ = gs⁻¹ * z⁻¹ by group)
                rw [hinv_p, hinv_v]; simp only [Matrix.mul_assoc]
            let S1 := pos.filter fun d => TcV.pair d.1 (ψz h) < 0
            let S2 := pos.filter fun d => TcV.pair d.1 (refS (ψz h)) < 0
            have hcard_lt : S2.card < S1.card := by
              let mirS : TcV.X r × TcV.X r → TcV.X r × TcV.X r :=
                fun d => (refX s d.1, d.2 - TcV.pair s.1 d.2 • s.2)
              have hmap : S2.image mirS ⊂ S1 := by
                refine Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨s, Finset.mem_filter.mpr ⟨hsPos, hs_neg⟩, ?_⟩
                · intro y hy
                  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hy
                  have hdPos := (Finset.mem_filter.mp hd).1
                  have hdNeg := (Finset.mem_filter.mp hd).2
                  have hpair_mir : TcV.pair (mirS d).1 (ψz h) = TcV.pair d.1 (refS (ψz h)) := by
                    simp only [mirS, refX, refS, pair_sub_l, pair_sub_r, pair_smul_l, pair_smul_r]
                    ring
                  have hd_ne_s : d ≠ s := fun he => by
                    have hps : TcV.pair s.1 (refS (ψz h)) = -TcV.pair s.1 (ψz h) := by
                      simp only [refS, pair_sub_r, pair_smul_r, h2 s hsD]; ring
                    rw [he] at hdNeg; omega
                  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hrefl s hsD d (Finset.mem_filter.mp hdPos).1,
                    simple_refl_pos (b := 0) (t := h) (d := s) (a := d)
                      hm hrefl h2 huniq hno2 hr hsD (by simp [TcV.pair]) (Finset.mem_filter.mp hsPos).2
                      (fun u huD _ hut v hvD _ hvt =>
                        (Finset.mem_filter.mp hsS).2 u (Finset.mem_filter.mpr ⟨huD, hut⟩)
                          v (Finset.mem_filter.mpr ⟨hvD, hvt⟩))
                      (Finset.mem_filter.mp hdPos).1 (by simp [TcV.pair]) (Finset.mem_filter.mp hdPos).2 hd_ne_s⟩,
                    by rwa [hpair_mir]⟩
                · intro hs_im
                  obtain ⟨d, hd, hd_eq⟩ := Finset.mem_image.mp hs_im
                  have hd_eq' : d = (-s.1, -s.2) := by
                    have hinv := congrArg mirS hd_eq
                    have hmi : mirS (mirS d) = d := RPar.Roots.mir_inv (h2 s hsD) d
                    have hms : mirS s = (-s.1, -s.2) := by
                      simp only [mirS, refX, h2 s hsD]; apply Prod.ext <;> dsimp <;> module
                    rwa [hmi, hms] at hinv
                  have hdh := (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).2
                  rw [hd_eq', pneg] at hdh
                  linarith [(Finset.mem_filter.mp hsPos).2]
              have hinj : Set.InjOn mirS S2 := (RPar.Roots.mir_inv (h2 s hsD)).injective.injOn
              rw [← Finset.card_image_of_injOn hinj]
              exact Finset.card_lt_card hmap
            have hlen_eq : lenOf (z * gs) hzg_N = S2.card := by
              dsimp only [lenOf]
              congr 1; ext d; simp only [Finset.mem_filter, S2, and_congr_right_iff]; intro _; rw [hψ_zg]
            rw [hlen_eq]
            exact hcard_lt
          have hzg_P0 : z * gs ∈ P0 := ih (lenOf (z * gs) hzg_N) hlt (z * gs) hzg_Q hzg_N rfl
          have hgs_P0 : gs ∈ P0 := ⟨hgs.1.1, fun i j hij => hgs.1.2 i j hij.ne⟩
          simpa [mul_assoc] using P0.mul_mem hzg_P0 (P0.inv_mem hgs_P0)
    intro x hxQ
    obtain ⟨p, q, z, hpG, hqG, hpH, hqH, hzN, hx_eq⟩ :=
      WG.bruhat (TcV.gd G) hm.irr hm.closed (RPar.Roots.torparam hm) (RPar.Roots.maxt hm)
        (WG.rank_one_of_reductive (TcV.gd G) hm.irr hm.closed (RPar.Roots.red hm)
          (RPar.Roots.torparam hm) (RPar.Roots.maxt hm))
        (degree w h) (hm.co h) x.val ⟨x, hQG hxQ, rfl⟩
    obtain ⟨gp, hgpG, rfl⟩ := hpG
    obtain ⟨gq, hgqG, rfl⟩ := hqG
    obtain ⟨gz, hgzG, rfl⟩ := hzN.1
    have hgpB0 : gp ∈ B0 := ⟨hgpG, (high_iff _ _).mp hpH⟩
    have hgqB0 : gq ∈ B0 := ⟨hgqG, (high_iff _ _).mp hqH⟩
    have hxeq : x = gp * gz * gq := Units.ext hx_eq
    have hgzQ : gz ∈ Q := by
      have : gz = gp⁻¹ * x * gq⁻¹ := by rw [hxeq]; group
      rw [this]; exact Q.mul_mem (Q.mul_mem (Q.inv_mem (hBQ hgpB0)) hxQ) (Q.inv_mem (hBQ hgqB0))
    have hgzP0 : gz ∈ P0 := hnorm_in_P0 gz hgzQ hzN
    rw [hxeq]
    exact P0.mul_mem (P0.mul_mem (hB0_le_P0 hgpB0) hgzP0) (hB0_le_P0 hgqB0)
  exact ⟨b0, href_b0h, le_antisymm hQ_le_P0 hP0_le_Q⟩

end StdParabolicClassify

end
end IRPC
