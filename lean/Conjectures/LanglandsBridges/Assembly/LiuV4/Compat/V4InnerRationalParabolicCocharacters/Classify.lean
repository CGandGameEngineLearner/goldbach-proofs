-- Adapted from the community proof Conjectures.LanglandsBridges.V4InnerRationalParabolicCocharacters.Classify in this repository.
-- Source revision 8fa8704ccaa999656a23ab15358d4ac9da0cd956, original Git blob c59310207205a3a9d1c0ae0b3a2c172ec759f0e1.
-- Import paths point to the compatible assembly copies. C3 is named PinOnlyC3 to avoid a declaration collision.
import Mathlib
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4RationalParabolicRadicalConjugacy
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4InnerRationalParabolicCocharacters.Alg
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4InnerRationalParabolicCocharacters.Parabolic

namespace IRPC
noncomputable section
open MvPolynomial Matrix Filter
open ResearchSupport.Defs.Ramanujan.PinOnlyC3
open FL PinLines RPar RPar.Roots LiuWeyl

section PosStreamHelpers
variable {n r : ℕ} {B : Type} [Field B] [IsAlgClosed B]
variable {G : Subgroup (Matrix (Fin n) (Fin n) B)ˣ}
variable {w : Fin n → TcV.X r} {D : Finset (TcV.X r × TcV.X r)}

private lemma ev_bind₁ {σ τ R : Type} [CommSemiring R] (a : τ → R)
    (f : σ → MvPolynomial τ R) (p : MvPolynomial σ R) :
    eval a (bind₁ f p) = eval (fun i => eval a (f i)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add u v hu hv => simp [map_add, hu, hv]
  | mul_X u i hu => simp [map_mul, hu]

private lemma finset_prod_zpow {ι A : Type} [CommGroup A] (s : Finset ι) (f : ι → A) (k : ℤ) :
    (∏ i ∈ s, f i) ^ k = ∏ i ∈ s, f i ^ k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, mul_zpow, ih]

private lemma inv_zpow_u {A : Type} [CommGroup A] (a : A) (k : ℤ) : a⁻¹ ^ k = (a ^ k)⁻¹ := by
  cases k with
  | ofNat m => simp
  | negSucc m => simp

lemma weight_entry_eq {T : TorusChart r G} (ht : ∀ t, (T.t t).val = TcV.T w t)
    {b : Weight r} {X : Matrix (Fin n) (Fin n) B} (hX : weight T b X)
    (z : TcV.X r) {p q : Fin n} (hpq : X p q ≠ 0) :
    degree w z p - degree w z q = TcV.pair b z := by
  have hdeg (c : Bˣ) : c ^ (degree w z p - degree w z q) = c ^ TcV.pair b z := by
    let t : SplitPoints r B := fun m => c ^ z m
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) B => M p q) (hX t)
    have hinv : ((T.t t)⁻¹).val = (T.t t).val⁻¹ := (TcV.un_inv (T.t t)).symm
    rw [hinv, ht t, RPar.Roots.Tpow w c z] at h
    have hTinv : (WY.pt (degree w z) c)⁻¹ = WY.pt (degree w z) c⁻¹ := by
      rw [Matrix.inv_eq_right_inv]; ext a b'
      simp only [WY.pt, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs
      · rw [inv_zpow c, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      · rfl
    rw [hTinv] at h
    simp only [WY.pt, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply,
      smul_eq_mul] at h
    have hev : (wtEval b t : Bˣ) = c ^ TcV.pair b z := by
      change ∏ m : Fin r, (c ^ z m) ^ b m = c ^ ∑ m : Fin r, b m * z m
      rw [← prod_zpow_sum]
      exact Finset.prod_congr rfl fun m _ => by rw [← zpow_mul c, mul_comm]
    have h1 : (((c ^ degree w z p : Bˣ) : B) * ((c⁻¹ ^ degree w z q : Bˣ) : B)) * X p q =
        ((c ^ TcV.pair b z : Bˣ) : B) * X p q := by
      rw [← hev]
      simpa [mul_assoc, mul_comm, mul_left_comm] using h
    have h2 := mul_right_cancel₀ hpq h1
    apply Units.ext
    rw [zpow_sub c, Units.val_mul]
    rw [inv_zpow c] at h2
    exact h2
  exact zpow_unique hdeg

lemma supported_posRay_sign {T : TorusChart r G} (ht : ∀ t, (T.t t).val = TcV.T w t)
    {a : Weight r} (z : TcV.X r) {X : Matrix (Fin n) (Fin n) B}
    (hX : X ∈ supported T (posRay a)) {p q : Fin n} (hpq : X p q ≠ 0) :
    (TcV.pair a z = 0 → degree w z p = degree w z q) ∧
    (0 ≤ TcV.pair a z → degree w z q ≤ degree w z p) ∧
    (0 < TcV.pair a z → degree w z q < degree w z p) := by
  refine Submodule.span_induction
    (p := fun Y _ => ∀ p q : Fin n, Y p q ≠ 0 →
      (TcV.pair a z = 0 → degree w z p = degree w z q) ∧
      (0 ≤ TcV.pair a z → degree w z q ≤ degree w z p) ∧
      (0 < TcV.pair a z → degree w z q < degree w z p))
    ?_ ?_ ?_ ?_ hX p q hpq
  · rintro Y ⟨b, ⟨i, j, hi, hj, hab⟩, hYb⟩ p q hne
    have heq := weight_entry_eq ht hYb z hne
    have hrel : (j : ℤ) * TcV.pair b z = (i : ℤ) * TcV.pair a z := by
      have h1 : TcV.pair (j • b) z = TcV.pair (i • a) z := by rw [hab]
      simpa [TcV.pair, Pi.smul_apply, nsmul_eq_mul, Finset.mul_sum, mul_assoc] using h1
    rw [← heq] at hrel
    refine ⟨fun h0 => ?_, fun hnn => ?_, fun hpos => ?_⟩
    · rw [h0, mul_zero] at hrel
      have : degree w z p - degree w z q = 0 := (mul_eq_zero.mp hrel).resolve_left (by omega)
      omega
    · have : 0 ≤ (j : ℤ) * (degree w z p - degree w z q) := by rw [hrel]; nlinarith
      nlinarith
    · have : 0 < (j : ℤ) * (degree w z p - degree w z q) := by rw [hrel]; nlinarith
      nlinarith
  · intro p q hne; exact absurd rfl hne
  · intro Y1 Y2 _ _ h1 h2 p q hne
    have hne' : Y1 p q ≠ 0 ∨ Y2 p q ≠ 0 := by
      by_contra! h; exact hne (by simp [h.1, h.2])
    rcases hne' with h | h
    · exact h1 p q h
    · exact h2 p q h
  · intro c Y _ hY p q hne
    have hne' : Y p q ≠ 0 := fun h => hne (by simp [h])
    exact hY p q hne'

lemma posStream_le_parab {T : TorusChart r G} (ht : ∀ t, (T.t t).val = TcV.T w t)
    {H : Subgroup (Matrix (Fin n) (Fin n) B)ˣ} (hHG : H ≤ G)
    {a : Weight r} {b : TcV.X r} (hnn : 0 ≤ TcV.pair a b) :
    posStream T H a ≤ parabSub G (degree w b) := by
  intro x hx
  refine ⟨hHG hx.1, fun p q hlt => ?_⟩
  by_contra hne
  have hne' : (x.val - 1) p q ≠ 0 := by
    rw [Matrix.sub_apply, Matrix.one_apply_ne (fun e => hlt.ne (congrArg _ e)), sub_zero]
    exact hne
  have hle := (supported_posRay_sign ht b hx.2.1 hne').2.1 hnn
  omega

lemma posStream_le_rad {T : TorusChart r G} (ht : ∀ t, (T.t t).val = TcV.T w t)
    {H : Subgroup (Matrix (Fin n) (Fin n) B)ˣ} (hHG : H ≤ G)
    {a : Weight r} {b : TcV.X r} (hpos : 0 < TcV.pair a b) :
    posStream T H a ≤ radSub G (degree w b) := by
  intro x hx
  refine ⟨hHG hx.1, fun p q hle => ?_⟩
  by_contra hne
  have hne' : (x.val - 1) p q ≠ 0 := sub_ne_zero.mpr hne
  have hlt := (supported_posRay_sign ht b hx.2.1 hne').2.2 hpos
  omega

lemma posStream_comm_diag {T : TorusChart r G} (ht : ∀ t, (T.t t).val = TcV.T w t)
    {H : Subgroup (Matrix (Fin n) (Fin n) B)ˣ}
    {a : Weight r} {b : TcV.X r} (h0 : TcV.pair a b = 0)
    {x : (Matrix (Fin n) (Fin n) B)ˣ} (hx : x ∈ posStream T H a) (c : Bˣ) :
    Commute x.val (WY.pt (degree w b) c) := by
  change x.val * WY.pt (degree w b) c = WY.pt (degree w b) c * x.val
  ext p q
  simp only [WY.pt, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hpq : p = q
  · subst hpq; ring
  · by_cases hne : x.val p q = 0
    · simp [hne]
    · have hne' : (x.val - 1) p q ≠ 0 := by
        rw [Matrix.sub_apply, Matrix.one_apply_ne hpq, sub_zero]; exact hne
      have heq := (supported_posRay_sign ht b hx.2.1 hne').1 h0
      rw [heq]; ring

end PosStreamHelpers

section ZariskiClosure
variable {n : ℕ} {B : Type} [Field B] [IsAlgClosed B]

def zclosureSet (S : Set (Matrix (Fin n) (Fin n) B)ˣ) : Set (Matrix (Fin n) (Fin n) B)ˣ :=
  {x | ∀ f : MvPolynomial (TcV.Z n) B,
    (∀ y ∈ S, eval (TcV.pt y.val y.inv) f = 0) → eval (TcV.pt x.val x.inv) f = 0}

lemma subset_zclosureSet (S : Set (Matrix (Fin n) (Fin n) B)ˣ) : S ⊆ zclosureSet S :=
  fun y hy f hf => hf y hy

lemma zclosureSet_van_iff (S : Set (Matrix (Fin n) (Fin n) B)ˣ) (f : MvPolynomial (TcV.Z n) B) :
    (∀ x ∈ zclosureSet S, eval (TcV.pt x.val x.inv) f = 0) ↔
      (∀ y ∈ S, eval (TcV.pt y.val y.inv) f = 0) :=
  ⟨fun h y hy => h y (subset_zclosureSet S hy), fun h x hx => hx f h⟩

lemma zclosureSet_mul_mem {H : Subgroup (Matrix (Fin n) (Fin n) B)ˣ}
    {x y : (Matrix (Fin n) (Fin n) B)ˣ}
    (hx : x ∈ zclosureSet H) (hy : y ∈ zclosureSet H) : x * y ∈ zclosureSet H := by
  let leftMulVars (a : (Matrix (Fin n) (Fin n) B)ˣ) : TcV.Z n → MvPolynomial (TcV.Z n) B := fun z =>
    match z with
    | (true, i, j) => ∑ k : Fin n, C (a.val i k) * X (true, k, j)
    | (false, i, j) => ∑ k : Fin n, X (false, i, k) * C (a.inv k j)
  let rightMulVars (b : (Matrix (Fin n) (Fin n) B)ˣ) : TcV.Z n → MvPolynomial (TcV.Z n) B := fun z =>
    match z with
    | (true, i, j) => ∑ k : Fin n, X (true, i, k) * C (b.val k j)
    | (false, i, j) => ∑ k : Fin n, C (b.inv i k) * X (false, k, j)
  have hevL (a b : (Matrix (Fin n) (Fin n) B)ˣ) (f : MvPolynomial (TcV.Z n) B) :
      eval (TcV.pt b.val b.inv) (bind₁ (leftMulVars a) f) =
        eval (TcV.pt (a * b).val (a * b).inv) f := by
    rw [ev_bind₁]; exact congrArg (fun g => eval g f) (funext fun ⟨t, i, j⟩ => by
    cases t
    · have hinv : (a * b).inv = b.inv * a.inv :=
        congrArg Units.val (show (a * b)⁻¹ = b⁻¹ * a⁻¹ by group)
      simp [leftMulVars, TcV.pt, hinv, Matrix.mul_apply]
    · simp [leftMulVars, TcV.pt, Matrix.mul_apply])
  have hevR (a b : (Matrix (Fin n) (Fin n) B)ˣ) (f : MvPolynomial (TcV.Z n) B) :
      eval (TcV.pt a.val a.inv) (bind₁ (rightMulVars b) f) =
        eval (TcV.pt (a * b).val (a * b).inv) f := by
    rw [ev_bind₁]; exact congrArg (fun g => eval g f) (funext fun ⟨t, i, j⟩ => by
    cases t
    · have hinv : (a * b).inv = b.inv * a.inv :=
        congrArg Units.val (show (a * b)⁻¹ = b⁻¹ * a⁻¹ by group)
      simp [rightMulVars, TcV.pt, hinv, Matrix.mul_apply]
    · simp [rightMulVars, TcV.pt, Matrix.mul_apply])
  intro f hf
  have h1 : ∀ b ∈ H, eval (TcV.pt (x * b).val (x * b).inv) f = 0 := by
    intro b hb
    rw [← hevR x b f]
    exact hx (bind₁ (rightMulVars b) f) fun a ha => by rw [hevR]; exact hf (a * b) (H.mul_mem ha hb)
  rw [← hevL x y f]
  exact hy (bind₁ (leftMulVars x) f) fun b hb => by rw [hevL]; exact h1 b hb

lemma zclosureSet_inv_mem {H : Subgroup (Matrix (Fin n) (Fin n) B)ˣ}
    {x : (Matrix (Fin n) (Fin n) B)ˣ} (hx : x ∈ zclosureSet H) : x⁻¹ ∈ zclosureSet H := by
  let invVars : TcV.Z n → MvPolynomial (TcV.Z n) B := fun z => X (!z.1, z.2)
  have hev (a : (Matrix (Fin n) (Fin n) B)ˣ) (f : MvPolynomial (TcV.Z n) B) :
      eval (TcV.pt a.val a.inv) (bind₁ invVars f) = eval (TcV.pt a⁻¹.val a⁻¹.inv) f := by
    rw [ev_bind₁]; exact congrArg (fun g => eval g f) (funext fun ⟨t, i, j⟩ => by
      cases t <;> simp [invVars, TcV.pt])
  intro f hf
  rw [← hev x f]
  exact hx (bind₁ invVars f) fun a ha => by rw [hev]; exact hf a⁻¹ (H.inv_mem ha)

def zclosure (H : Subgroup (Matrix (Fin n) (Fin n) B)ˣ) : Subgroup (Matrix (Fin n) (Fin n) B)ˣ where
  carrier := zclosureSet (H : Set (Matrix (Fin n) (Fin n) B)ˣ)
  one_mem' := fun f hf => hf 1 H.one_mem
  mul_mem' := fun hx hy => zclosureSet_mul_mem hx hy
  inv_mem' := fun hx => zclosureSet_inv_mem hx

private lemma mem_zclosure {H : Subgroup (Matrix (Fin n) (Fin n) B)ˣ} {x : (Matrix (Fin n) (Fin n) B)ˣ} :
    x ∈ zclosure H ↔ ∀ f : MvPolynomial (TcV.Z n) B,
      (∀ y ∈ H, eval (TcV.pt y.val y.inv) f = 0) → eval (TcV.pt x.val x.inv) f = 0 := Iff.rfl

lemma le_zclosure (H : Subgroup (Matrix (Fin n) (Fin n) B)ˣ) : H ≤ zclosure H :=
  fun x hx => mem_zclosure.mpr fun f hf => hf x hx

lemma zclosure_closed (H : Subgroup (Matrix (Fin n) (Fin n) B)ˣ) : ZClosed (zclosure H) := by
  intro x hx
  refine mem_zclosure.mpr fun f hf => ?_
  have h1 := hx f fun y hy => by rw [entriesInv_eq_pt y]; exact mem_zclosure.mp hy f hf
  rwa [← entriesInv_eq_pt x]

lemma zclosure_le_of_closed {H K : Subgroup (Matrix (Fin n) (Fin n) B)ˣ}
    (hHK : H ≤ K) (hKc : ZClosed K) : zclosure H ≤ K :=
  fun x hx => hKc x fun f hf => by
    rw [entriesInv_eq_pt x]
    exact mem_zclosure.mp hx f fun y hy => by rw [← entriesInv_eq_pt y]; exact hf y (hHK hy)

lemma zclosure_irred_of_irred {H : Subgroup (Matrix (Fin n) (Fin n) B)ˣ}
    (hHi : ZIrreducible H) : ZIrreducible (zclosure H) := by
  rw [← conn_iff] at hHi ⊢
  intro f g hfg
  have h1 := hHi f g (fun y hy => hfg y (le_zclosure H hy))
  exact h1.imp (fun h x hx => mem_zclosure.mp hx f h) (fun h x hx => mem_zclosure.mp hx g h)

lemma zclosure_unip_of_unip {H : Subgroup (Matrix (Fin n) (Fin n) B)ˣ}
    (hHu : ∀ x ∈ H, (x.val - 1) ^ n = 0) : ∀ x ∈ zclosure H, (x.val - 1) ^ n = 0 := by
  let Mpoly : Matrix (Fin n) (Fin n) (MvPolynomial (TcV.Z n) B) :=
    Matrix.of fun i j => X (true, i, j) - C ((1 : Matrix (Fin n) (Fin n) B) i j)
  have hev (x : (Matrix (Fin n) (Fin n) B)ˣ) (i j : Fin n) :
      eval (TcV.pt x.val x.inv) ((Mpoly ^ n) i j) = ((x.val - 1) ^ n) i j := by
    have hm : Mpoly.map (eval (TcV.pt x.val x.inv)) = x.val - 1 := by
      ext a b; simp [Mpoly, TcV.pt]
    have hpow : ∀ k : ℕ, (Mpoly ^ k).map (eval (TcV.pt x.val x.inv)) = (x.val - 1) ^ k := by
      intro k; induction k with
      | zero => ext a b; simp [Matrix.one_apply]
      | succ k ih =>
        rw [pow_succ, pow_succ, ← ih, ← hm]
        ext a b; simp [Matrix.mul_apply, map_sum, map_mul]
    exact congrArg (fun M : Matrix (Fin n) (Fin n) B => M i j) (hpow n)
  intro x hx
  ext i j
  rw [← hev x i j]
  exact mem_zclosure.mp hx ((Mpoly ^ n) i j) fun y hy => by rw [hev, hHu y hy]; rfl

lemma zclosure_normal_of_normal {H K : Subgroup (Matrix (Fin n) (Fin n) B)ˣ}
    (hHK : H ≤ K) (hKc : ZClosed K) (hN : ∀ g ∈ K, ∀ y ∈ H, g * y * g⁻¹ ∈ H) :
    NormalIn (zclosure H) K := by
  refine ⟨zclosure_le_of_closed hHK hKc, fun g hg x hx => mem_zclosure.mpr fun f hf => ?_⟩
  rw [← eval_conjVars g x f]
  exact mem_zclosure.mp hx (bind₁ (conjVars g) f) fun y hy => by
    rw [eval_conjVars]; exact hf (g * y * g⁻¹) (hN g hg y hy)

lemma zclosure_mul_irred {H K : Subgroup (Matrix (Fin n) (Fin n) B)ˣ}
    (hHi : ZIrreducible H) (hKi : ZIrreducible K)
    (hHK : ∀ k ∈ K, ∀ h ∈ H, k * h * k⁻¹ ∈ H) :
    ZIrreducible (zclosure (H ⊔ K)) := by
  have hmul_sub : ∀ x ∈ H ⊔ K, ∃ h ∈ H, ∃ k ∈ K, x = h * k := by
    let Ssub : Subgroup (Matrix (Fin n) (Fin n) B)ˣ :=
      { carrier := {x | ∃ h ∈ H, ∃ k ∈ K, x = h * k}
        one_mem' := ⟨1, H.one_mem, 1, K.one_mem, (mul_one 1).symm⟩
        mul_mem' := by
          rintro _ _ ⟨h1, hh1, k1, hk1, rfl⟩ ⟨h2, hh2, k2, hk2, rfl⟩
          exact ⟨h1 * (k1 * h2 * k1⁻¹), H.mul_mem hh1 (hHK k1 hk1 h2 hh2),
            k1 * k2, K.mul_mem hk1 hk2, by group⟩
        inv_mem' := by
          rintro _ ⟨h1, hh1, k1, hk1, rfl⟩
          exact ⟨k1⁻¹ * h1⁻¹ * k1, by simpa using hHK k1⁻¹ (K.inv_mem hk1) h1⁻¹ (H.inv_mem hh1),
            k1⁻¹, K.inv_mem hk1, by group⟩ }
    have hsub : H ⊔ K ≤ Ssub :=
      sup_le (fun y hy => ⟨y, hy, 1, K.one_mem, (mul_one y).symm⟩)
             (fun y hy => ⟨1, H.one_mem, y, hy, (one_mul y).symm⟩)
    exact fun x hx => hsub hx
  rw [← conn_iff]
  intro f g hfg
  have hzv (q : MvPolynomial (TcV.Z n) B) :
      (∀ x ∈ zclosure (H ⊔ K), eval (TcV.pt x.val x.inv) q = 0) ↔
      (∀ y ∈ H ⊔ K, eval (TcV.pt y.val y.inv) q = 0) :=
    ⟨fun h y hy => h y (le_zclosure _ hy), fun h x hx => mem_zclosure.mp hx q h⟩
  rw [hzv f, hzv g]
  have hset : ∀ x ∈ H ⊔ K, eval (TcV.pt x.val x.inv) (f * g) = 0 :=
    fun x hx => hfg x (le_zclosure _ hx)
  have hprod : ∀ h ∈ H, ∀ k ∈ K, eval (TcV.pt (h * k).val (h * k).inv) (f * g) = 0 :=
    fun h hh k hk => hset (h * k) (Subgroup.mul_mem _ (Subgroup.mem_sup_left hh) (Subgroup.mem_sup_right hk))
  have hirr_prod : ∀ p q : MvPolynomial (TcV.Z n) B,
      (∀ h ∈ H, ∀ k ∈ K, eval (TcV.pt (h * k).val (h * k).inv) (p * q) = 0) →
      (∀ h ∈ H, ∀ k ∈ K, eval (TcV.pt (h * k).val (h * k).inv) p = 0) ∨
      (∀ h ∈ H, ∀ k ∈ K, eval (TcV.pt (h * k).val (h * k).inv) q = 0) := by
    intro p q hpq
    by_contra! hne
    obtain ⟨⟨h1, hh1, k1, hk1, hp1⟩, ⟨h2, hh2, k2, hk2, hq2⟩⟩ := hne
    have hK_ex (p' q' : MvPolynomial (TcV.Z n) B) (h : (Matrix (Fin n) (Fin n) B)ˣ)
        (k : (Matrix (Fin n) (Fin n) B)ˣ) (hk : k ∈ K) :=
      hKi
    let leftV (h : (Matrix (Fin n) (Fin n) B)ˣ) : TcV.Z n → MvPolynomial (TcV.Z n) B := fun z =>
      match z with
      | (true, i, j) => ∑ t : Fin n, C (h.val i t) * X (true, t, j)
      | (false, i, j) => ∑ t : Fin n, X (false, i, t) * C (h.inv t j)
    let rightV (k : (Matrix (Fin n) (Fin n) B)ˣ) : TcV.Z n → MvPolynomial (TcV.Z n) B := fun z =>
      match z with
      | (true, i, j) => ∑ t : Fin n, X (true, i, t) * C (k.val t j)
      | (false, i, j) => ∑ t : Fin n, C (k.inv i t) * X (false, t, j)
    have hevL (h k : (Matrix (Fin n) (Fin n) B)ˣ) (r : MvPolynomial (TcV.Z n) B) :
        eval (TcV.pt k.val k.inv) (bind₁ (leftV h) r) = eval (TcV.pt (h * k).val (h * k).inv) r := by
      rw [ev_bind₁]; exact congrArg (fun g => eval g r) (funext fun ⟨t, i, j⟩ => by
      cases t
      · have hinv : (h * k).inv = k.inv * h.inv :=
          congrArg Units.val (show (h * k)⁻¹ = k⁻¹ * h⁻¹ by group)
        simp [leftV, TcV.pt, hinv, Matrix.mul_apply]
      · simp [leftV, TcV.pt, Matrix.mul_apply])
    have hevR (h k : (Matrix (Fin n) (Fin n) B)ˣ) (r : MvPolynomial (TcV.Z n) B) :
        eval (TcV.pt h.val h.inv) (bind₁ (rightV k) r) = eval (TcV.pt (h * k).val (h * k).inv) r := by
      rw [ev_bind₁]; exact congrArg (fun g => eval g r) (funext fun ⟨t, i, j⟩ => by
      cases t
      · have hinv : (h * k).inv = k.inv * h.inv :=
          congrArg Units.val (show (h * k)⁻¹ = k⁻¹ * h⁻¹ by group)
        simp [rightV, TcV.pt, hinv, Matrix.mul_apply]
      · simp [rightV, TcV.pt, Matrix.mul_apply])
    have hdisj : ∀ h ∈ H,
        (∀ k ∈ K, eval (TcV.pt (h * k).val (h * k).inv) p = 0) ∨
        (∀ k ∈ K, eval (TcV.pt (h * k).val (h * k).inv) q = 0) := fun h hh => by
      have hm : ∀ k ∈ K, eval (TcV.pt k.val k.inv) (bind₁ (leftV h) p * bind₁ (leftV h) q) = 0 := by
        intro k hk; rw [← map_mul, hevL]; exact hpq h hh k hk
      rcases (conn_iff K).mpr hKi _ _ hm with hp' | hq'
      · left; intro k hk; rw [← hevL]; exact hp' k hk
      · right; intro k hk; rw [← hevL]; exact hq' k hk
    have := hHi (bind₁ (rightV k1) p) (bind₁ (rightV k2) q)
      ⟨h1, hh1, by rw [entriesInv_eq_pt, hevR]; exact hp1⟩
      ⟨h2, hh2, by rw [entriesInv_eq_pt, hevR]; exact hq2⟩
    obtain ⟨h0, hh0, hp0, hq0⟩ := this
    rw [entriesInv_eq_pt, hevR] at hp0 hq0
    rcases hdisj h0 hh0 with hp' | hq'
    · exact hp0 (hp' k1 hk1)
    · exact hq0 (hq' k2 hk2)
  rcases hirr_prod f g hprod with hf | hg
  · left; intro x hx; obtain ⟨h, hh, k, hk, rfl⟩ := hmul_sub x hx; exact hf h hh k hk
  · right; intro x hx; obtain ⟨h, hh, k, hk, rfl⟩ := hmul_sub x hx; exact hg h hh k hk

lemma zclosure_solvable_of_solvable {H : Subgroup (Matrix (Fin n) (Fin n) B)ˣ}
    (hHs : Group.IsSolvable H) : Group.IsSolvable (zclosure H) := by
  have hcomm_cl : ∀ (A B' K' : Subgroup (Matrix (Fin n) (Fin n) B)ˣ),
      (∀ a ∈ A, ∀ b ∈ B', a * b * a⁻¹ * b⁻¹ ∈ K') →
      ∀ a ∈ zclosure A, ∀ b ∈ zclosure B', a * b * a⁻¹ * b⁻¹ ∈ zclosure K' := by
    intro A B' K' hsub a ha b hb
    let commL (g : (Matrix (Fin n) (Fin n) B)ˣ) : TcV.Z n → MvPolynomial (TcV.Z n) B := fun z =>
      match z with
      | (true, i, j) => ∑ k : Fin n, ∑ l : Fin n, ∑ t : Fin n,
          MvPolynomial.C (g.val i k * g.inv t l) * X (true, k, t) * X (false, l, j)
      | (false, i, j) => ∑ k : Fin n, ∑ l : Fin n, ∑ t : Fin n,
          MvPolynomial.C (g.val k l * g.inv t j) * X (true, i, k) * X (false, l, t)
    let commR (h : (Matrix (Fin n) (Fin n) B)ˣ) : TcV.Z n → MvPolynomial (TcV.Z n) B := fun z =>
      match z with
      | (true, i, j) => ∑ k : Fin n, ∑ l : Fin n, ∑ t : Fin n,
          MvPolynomial.C (h.val k t * h.inv l j) * X (true, i, k) * X (false, t, l)
      | (false, i, j) => ∑ k : Fin n, ∑ l : Fin n, ∑ t : Fin n,
          MvPolynomial.C (h.val i k * h.inv l t) * X (true, k, l) * X (false, t, j)
    have hevL (g h : (Matrix (Fin n) (Fin n) B)ˣ) (f : MvPolynomial (TcV.Z n) B) :
        eval (TcV.pt h.val h.inv) (bind₁ (commL g) f) =
          eval (TcV.pt (g * h * g⁻¹ * h⁻¹).val (g * h * g⁻¹ * h⁻¹).inv) f := by
      rw [ev_bind₁]; exact congrArg (fun q => eval q f) (funext fun ⟨b', i, j⟩ => by
      cases b'
      · have hinv : (g * h * g⁻¹ * h⁻¹).inv = h.val * g.val * h.inv * g.inv :=
          congrArg Units.val (show (g * h * g⁻¹ * h⁻¹)⁻¹ = h * g * h⁻¹ * g⁻¹ by group)
        simp only [commL, map_sum, map_mul, eval_C, eval_X, TcV.pt, Bool.false_eq_true,
          ↓reduceIte, hinv, Matrix.mul_apply, Finset.sum_mul]
        -- Goal: ∑ k, ∑ l, ∑ t, g k l * g⁻¹ t j * h i k * h⁻¹ l t
        --     = ∑ t, ∑ l, ∑ k, h i k * g k l * h⁻¹ l t * g⁻¹ t j
        calc ∑ k, ∑ l, ∑ t, g.val k l * g.inv t j * h.val i k * h.inv l t
          = ∑ k, ∑ t, ∑ l, g.val k l * g.inv t j * h.val i k * h.inv l t :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ t, ∑ k, ∑ l, g.val k l * g.inv t j * h.val i k * h.inv l t := Finset.sum_comm
          _ = ∑ t, ∑ l, ∑ k, g.val k l * g.inv t j * h.val i k * h.inv l t :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ t, ∑ l, ∑ k, h.val i k * g.val k l * h.inv l t * g.inv t j :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                Finset.sum_congr rfl fun _ _ => by ring
      · have hval : (g * h * g⁻¹ * h⁻¹).val = g.val * h.val * g.inv * h.inv := rfl
        simp only [commL, map_sum, map_mul, eval_C, eval_X, TcV.pt,
          ↓reduceIte, hval, Matrix.mul_apply, Finset.sum_mul]
        -- Goal: ∑ k, ∑ l, ∑ t, g i k * g⁻¹ t l * h k t * h⁻¹ l j
        --     = ∑ l, ∑ t, ∑ k, g i k * h k t * g⁻¹ t l * h⁻¹ l j
        calc ∑ k, ∑ l, ∑ t, g.val i k * g.inv t l * h.val k t * h.inv l j
          = ∑ l, ∑ k, ∑ t, g.val i k * g.inv t l * h.val k t * h.inv l j := Finset.sum_comm
          _ = ∑ l, ∑ t, ∑ k, g.val i k * g.inv t l * h.val k t * h.inv l j :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ l, ∑ t, ∑ k, g.val i k * h.val k t * g.inv t l * h.inv l j :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                Finset.sum_congr rfl fun _ _ => by ring)
    have hevR (g h : (Matrix (Fin n) (Fin n) B)ˣ) (f : MvPolynomial (TcV.Z n) B) :
        eval (TcV.pt g.val g.inv) (bind₁ (commR h) f) =
          eval (TcV.pt (g * h * g⁻¹ * h⁻¹).val (g * h * g⁻¹ * h⁻¹).inv) f := by
      rw [ev_bind₁]; exact congrArg (fun q => eval q f) (funext fun ⟨b', i, j⟩ => by
      cases b'
      · have hinv : (g * h * g⁻¹ * h⁻¹).inv = h.val * g.val * h.inv * g.inv :=
          congrArg Units.val (show (g * h * g⁻¹ * h⁻¹)⁻¹ = h * g * h⁻¹ * g⁻¹ by group)
        simp only [commR, map_sum, map_mul, eval_C, eval_X, TcV.pt, Bool.false_eq_true,
          ↓reduceIte, hinv, Matrix.mul_apply, Finset.sum_mul]
        calc ∑ k, ∑ l, ∑ t, h.val i k * h.inv l t * g.val k l * g.inv t j
          = ∑ k, ∑ t, ∑ l, h.val i k * h.inv l t * g.val k l * g.inv t j :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ t, ∑ k, ∑ l, h.val i k * h.inv l t * g.val k l * g.inv t j := Finset.sum_comm
          _ = ∑ t, ∑ l, ∑ k, h.val i k * h.inv l t * g.val k l * g.inv t j :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ t, ∑ l, ∑ k, h.val i k * g.val k l * h.inv l t * g.inv t j :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                Finset.sum_congr rfl fun _ _ => by ring
      · have hval : (g * h * g⁻¹ * h⁻¹).val = g.val * h.val * g.inv * h.inv := rfl
        simp only [commR, map_sum, map_mul, eval_C, eval_X, TcV.pt, Bool.false_eq_true,
          ↓reduceIte, hval, Matrix.mul_apply, Finset.sum_mul]
        calc ∑ k, ∑ l, ∑ t, h.val k t * h.inv l j * g.val i k * g.inv t l
          = ∑ l, ∑ k, ∑ t, h.val k t * h.inv l j * g.val i k * g.inv t l := Finset.sum_comm
          _ = ∑ l, ∑ t, ∑ k, h.val k t * h.inv l j * g.val i k * g.inv t l :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ l, ∑ t, ∑ k, g.val i k * h.val k t * g.inv t l * h.inv l j :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                Finset.sum_congr rfl fun _ _ => by ring)
    refine mem_zclosure.mpr fun f hf => ?_
    have h1 : ∀ y ∈ B', eval (TcV.pt (a * y * a⁻¹ * y⁻¹).val (a * y * a⁻¹ * y⁻¹).inv) f = 0 := by
      intro y hy
      rw [← hevR a y f]
      exact mem_zclosure.mp ha (bind₁ (commR y) f) fun x hx => by rw [hevR]; exact hf _ (hsub x hx y hy)
    rw [← hevL a b f]
    exact mem_zclosure.mp hb (bind₁ (commL a) f) fun y hy => by rw [hevL]; exact h1 y hy
  have hder : ∀ m : ℕ, (Subgroup.derivedSeries (zclosure H) m).map (zclosure H).subtype ≤
      zclosure ((Subgroup.derivedSeries H m).map H.subtype) := by
    intro m; induction m with
    | zero =>
      rintro _ ⟨x, _, rfl⟩
      have heq : (Subgroup.derivedSeries H 0).map H.subtype = H := by
        ext y; simp [Subgroup.derivedSeries_zero]
      rw [heq]; exact x.property
    | succ m ih =>
      rintro _ ⟨x, hx, rfl⟩
      have hx' : x ∈ ⁅Subgroup.derivedSeries (zclosure H) m, Subgroup.derivedSeries (zclosure H) m⁆ := hx
      rw [Subgroup.commutator_def] at hx'
      let target : Subgroup (zclosure H) :=
        { carrier := {y | y.val ∈ zclosure ((Subgroup.derivedSeries H (m + 1)).map H.subtype)}
          one_mem' := (zclosure _).one_mem
          mul_mem' := fun h1 h2 => (zclosure _).mul_mem h1 h2
          inv_mem' := fun h1 => (zclosure _).inv_mem h1 }
      have hle : Subgroup.closure {g | ∃ p ∈ Subgroup.derivedSeries (zclosure H) m,
          ∃ q ∈ Subgroup.derivedSeries (zclosure H) m, p * q * p⁻¹ * q⁻¹ = g} ≤ target := by
        rw [Subgroup.closure_le]
        rintro _ ⟨a, ha, b, hb, rfl⟩
        have ha' : a.val ∈ zclosure ((Subgroup.derivedSeries H m).map H.subtype) := ih ⟨a, ha, rfl⟩
        have hb' : b.val ∈ zclosure ((Subgroup.derivedSeries H m).map H.subtype) := ih ⟨b, hb, rfl⟩
        have hsub : ∀ u ∈ (Subgroup.derivedSeries H m).map H.subtype,
            ∀ v ∈ (Subgroup.derivedSeries H m).map H.subtype,
            u * v * u⁻¹ * v⁻¹ ∈ (Subgroup.derivedSeries H (m + 1)).map H.subtype := by
          rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
          exact ⟨u * v * u⁻¹ * v⁻¹, Subgroup.subset_closure ⟨u, hu, v, hv, rfl⟩, rfl⟩
        exact hcomm_cl _ _ _ hsub a.val ha' b.val hb'
      exact hle hx'
  obtain ⟨m, hm⟩ := hHs.solvable
  refine ⟨⟨m, ?_⟩⟩
  rw [eq_bot_iff]
  intro x hx
  have hmem := hder m ⟨x, hx, rfl⟩
  rw [hm] at hmem
  have hbot_cl : zclosure (⊥ : Subgroup (Matrix (Fin n) (Fin n) B)ˣ) = ⊥ :=
    le_antisymm (zclosure_le_of_closed le_rfl (by
      intro y hy
      have h1 : ∀ i j, y.val i j = (1 : Matrix (Fin n) (Fin n) B) i j := fun i j => by
        have := hy (X (true, i, j) - C ((1 : Matrix (Fin n) (Fin n) B) i j)) fun z hz => by
          have hz1 : z = 1 := hz; subst hz1; simp [entriesInv]
        simpa [entriesInv, sub_eq_zero] using this
      exact Units.ext (Matrix.ext h1))) bot_le
  have hmap_bot : ((⊥ : Subgroup H).map H.subtype) = ⊥ := by simp
  rw [hmap_bot, hbot_cl] at hmem
  exact Subtype.ext hmem

end ZariskiClosure

section NormalizerAction
variable {n r : ℕ} {B : Type} [Field B] [IsAlgClosed B]
variable {G : Subgroup (Matrix (Fin n) (Fin n) B)ˣ}
variable {w : Fin n → TcV.X r} {D : Finset (TcV.X r × TcV.X r)}

lemma deg_eq_of_pt_eq (hm : Shape G w D) {z1 z2 : TcV.X r}
    (h : ∀ c : Bˣ, WY.pt (degree w z1) c = WY.pt (degree w z2) c) : z1 = z2 := by
  apply degreeInj hm.2.2.2.1
  funext i
  exact zpow_unique fun c => Units.ext (by
    have := congrArg (fun M : Matrix (Fin n) (Fin n) B => M i i) (h c)
    simpa [WY.pt] using this)

lemma co_eq_degree (hm : Shape G w D) {v : Fin n → ℤ} (hv : WY.co (TcV.pts G) v) :
    ∃ z : TcV.X r, degree w z = v := by
  choose e he using fun j => hm.2.2.2.1.sum (Pi.single j 1)
  let z : TcV.X r := fun j => ∑ i : Fin n, e j i * v i
  refine ⟨z, funext fun i0 => ?_⟩
  have hdeg (c : Bˣ) : c ^ degree w z i0 = c ^ v i0 := by
    obtain ⟨t, ht⟩ := RPar.Roots.torus hm (WY.pt v c)
      ⟨hv c, fun i j hij => Matrix.diagonal_apply_ne _ hij⟩
    have ht_eq (j : Fin r) : t j = c ^ z j := by
      have hprod : ∏ i : Fin n, (WY.pt v c i i) ^ (e j i) = (t j).val := by
        have hdiag (i : Fin n) : WY.pt v c i i = (TcV.ev t (w i)).val := by
          have := congrArg (fun M : Matrix (Fin n) (Fin n) B => M i i) ht
          simpa [WY.pt, TcV.T] using this
        have hu : ∏ i : Fin n, (TcV.ev t (w i)) ^ (e j i) = t j := by
          unfold TcV.ev
          simp_rw [finset_prod_zpow, ← RPar.Roots.tzpm]
          rw [Finset.prod_comm]
          have hstep (m : Fin r) : ∏ i : Fin n, t m ^ (w i m * e j i) =
              t m ^ (∑ i : Fin n, e j i * w i m) := by
            rw [prod_zpow_sum]
            exact congrArg (t m ^ ·) (Finset.sum_congr rfl fun i _ => mul_comm _ _)
          simp_rw [hstep]
          have hej (m : Fin r) : ∑ i : Fin n, e j i * w i m = (Pi.single j (1 : ℤ) : TcV.X r) m := by
            simpa [TcV.each] using (congrFun (he j) m).symm
          simp_rw [hej, Pi.single_apply]
          rw [Finset.prod_eq_single j]
          · simp
          · intro m _ hm'; simp [hm']
          · intro h; exact absurd (Finset.mem_univ j) h
        have hval := congrArg Units.val hu
        rw [show (∏ i : Fin n, TcV.ev t (w i) ^ e j i : Bˣ).val =
          ∏ i : Fin n, (TcV.ev t (w i) ^ e j i : Bˣ).val from map_prod (Units.coeHom B) _ _] at hval
        rw [← hval]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [hdiag i, Units.val_zpow_eq_zpow_val]
      have hl : ∏ i : Fin n, (WY.pt v c i i) ^ (e j i) = (c ^ z j).val := by
        have h1 : ∏ i : Fin n, (c ^ v i) ^ (e j i) = c ^ z j := by
          simp_rw [← zpow_mul c]
          rw [prod_zpow_sum]
          exact congrArg (c ^ ·) (Finset.sum_congr rfl fun i _ => mul_comm _ _)
        have hval := congrArg Units.val h1
        rw [show (∏ i : Fin n, (c ^ v i) ^ e j i : Bˣ).val =
          ∏ i : Fin n, ((c ^ v i) ^ e j i : Bˣ).val from map_prod (Units.coeHom B) _ _] at hval
        rw [← hval]
        refine Finset.prod_congr rfl fun i _ => by simp [WY.pt, Units.val_zpow_eq_zpow_val]
      exact Units.ext (hprod.symm.trans hl)
    have hdiag := congrArg (fun M : Matrix (Fin n) (Fin n) B => M i0 i0) ht
    simp only [WY.pt, TcV.T, Matrix.diagonal_apply_eq] at hdiag
    have hev : TcV.ev t (w i0) = c ^ degree w z i0 := by
      unfold TcV.ev degree TcV.pair
      simp_rw [ht_eq, ← zpow_mul c]
      rw [prod_zpow_sum]
      exact congrArg (c ^ ·) (Finset.sum_congr rfl fun j _ => mul_comm _ _)
    exact Units.ext ((hdiag.trans (congrArg Units.val hev)).symm)
  exact zpow_unique hdeg

lemma normal_co_X (hm : Shape G w D) {g : (Matrix (Fin n) (Fin n) B)ˣ}
    (hg : WY.normal (TcV.pts G) g.val) (z : TcV.X r) :
    ∃ z' : TcV.X r, ∀ c : Bˣ, g.val * WY.pt (degree w z) c * g.inv = WY.pt (degree w z') c := by
  obtain ⟨v, hv, hv'⟩ := WG.normal_co (TcV.gd G) hg (hm.co z)
  obtain ⟨z', rfl⟩ := co_eq_degree hm hv
  refine ⟨z', fun c => ?_⟩
  rw [show g.inv = g.val⁻¹ from (TcV.un_inv g).symm]
  exact hv' c

lemma normal_map_root (hm : Shape G w D) {g : (Matrix (Fin n) (Fin n) B)ˣ}
    (hg : WY.normal (TcV.pts G) g.val)
    {φ : TcV.X r → TcV.X r}
    (hφ : ∀ z c, g.val * WY.pt (degree w z) c * g.inv = WY.pt (degree w (φ z)) c)
    {d : TcV.X r × TcV.X r} (hd : d ∈ D) :
    ∃ d' ∈ D, ∀ z : TcV.X r, TcV.pair d'.1 (φ z) = TcV.pair d.1 z := by
  obtain ⟨⟨_, A, hpin⟩, _⟩ := (hm.2.2.2.2.2.2 d.1 d.2).mp hd
  have hlieA : WG.lie (TcV.pts G) A := RPar.Roots.pinLie hpin
  let A' : Matrix (Fin n) (Fin n) B := g.val * A * g.inv
  have hA'ne : A' ≠ 0 := by
    intro h0; apply hpin.1
    calc A = g.inv * A' * g.val := by
            dsimp only [A']
            simp only [Matrix.mul_assoc, g.inv_val, Matrix.mul_one]
            rw [← Matrix.mul_assoc g.inv g.val, g.inv_val, Matrix.one_mul]
      _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
  have hlieA' : WG.lie (TcV.pts G) A' := by
    intro f hf
    let cv : (Fin n × Fin n) → WG.P B n := fun ij =>
      ∑ a : Fin n, ∑ b : Fin n, C (g.val ij.1 a * g.inv b ij.2) * X (a, b)
    have hcoeff := hlieA (bind₁ cv f) (by
      intro x hx
      rw [ev_bind₁]
      have hcomp : eval (fun ij => eval (WG.coords x) (cv ij)) f =
          eval (WG.coords (g.val * x * g.inv)) f := by
        exact congrArg (fun q => eval q f) (funext fun ⟨i, j⟩ => by
        simp only [cv, map_sum, map_mul, eval_C, eval_X, WG.coords, Matrix.mul_apply,
          Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring)
      rw [hcomp]
      obtain ⟨y, hy, rfl⟩ := hx
      have hgG : g ∈ G := by obtain ⟨u, hu, he⟩ := hg.1; exact (Units.ext he : u = g) ▸ hu
      exact hf _ ⟨g * y * g⁻¹, G.mul_mem (G.mul_mem hgG hy) (G.inv_mem hgG), rfl⟩)
    have hline : (MvPolynomial.eval₂ Polynomial.C (WG.coords (WG.line A')) f) =
        (MvPolynomial.eval₂ Polynomial.C (WG.coords (WG.line A)) (bind₁ cv f)) := by
      have hind : ∀ p : WG.P B n,
          eval₂ Polynomial.C (fun ij => eval₂ Polynomial.C (WG.coords (WG.line A)) (cv ij)) p =
          eval₂ Polynomial.C (WG.coords (WG.line A)) (bind₁ cv p) := by
        intro p; induction p using MvPolynomial.induction_on with
        | C c => simp
        | add u v hu hv => simp [map_add, hu, hv]
        | mul_X u ij hu => simp [map_mul, hu]
      rw [← hind f]
      refine congrArg (fun q => eval₂ Polynomial.C q f) (funext fun ⟨i, j⟩ => ?_)
      have hmul1 : ∑ a, ∑ b, g.val i a * (1 : Matrix (Fin n) (Fin n) B) a b * g.inv b j =
          (1 : Matrix (Fin n) (Fin n) B) i j := by
        have := congrArg (fun M : Matrix (Fin n) (Fin n) B => M i j)
          (show g.val * 1 * g.inv = 1 by rw [Matrix.mul_one, g.val_inv])
        rw [show (∑ a, ∑ b, g.val i a * (1 : Matrix (Fin n) (Fin n) B) a b * g.inv b j) =
            ∑ a, g.val i a * g.inv a j from Finset.sum_congr rfl fun a _ => by
          simp [Matrix.one_apply]]
        simpa [Matrix.mul_apply] using this
      have hmulA : ∑ a, ∑ b, g.val i a * A a b * g.inv b j = (g.val * A * g.inv) i j := by
        rw [Matrix.mul_apply]; simp_rw [Matrix.mul_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
      have hlhs : WG.coords (WG.line A') (i, j) =
          Polynomial.C (∑ a, ∑ b, g.val i a * (1 : Matrix (Fin n) (Fin n) B) a b * g.inv b j) +
          Polynomial.C (∑ a, ∑ b, g.val i a * A a b * g.inv b j) * Polynomial.X := by
        rw [hmul1, hmulA]
        simp [WG.coords, WG.line, A']
      have hrhs : eval₂ Polynomial.C (WG.coords (WG.line A)) (cv (i, j)) =
          Polynomial.C (∑ a, ∑ b, g.val i a * (1 : Matrix (Fin n) (Fin n) B) a b * g.inv b j) +
          Polynomial.C (∑ a, ∑ b, g.val i a * A a b * g.inv b j) * Polynomial.X := by
        calc eval₂ Polynomial.C (WG.coords (WG.line A)) (cv (i, j))
          = ∑ a : Fin n, ∑ b : Fin n,
              Polynomial.C (g.val i a * g.inv b j) *
                (Polynomial.C ((1 : Matrix (Fin n) (Fin n) B) a b) +
                  Polynomial.C (A a b) * Polynomial.X) := by
              rw [show cv (i, j) = ∑ a : Fin n, ∑ b : Fin n, C (g.val i a * g.inv b j) * X (a, b) from rfl]
              change (eval₂Hom Polynomial.C (WG.coords (WG.line A)))
                (∑ a : Fin n, ∑ b : Fin n, C (g.val i a * g.inv b j) * X (a, b)) = _
              rw [map_sum]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [map_sum]
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [map_mul, coe_eval₂Hom, eval₂_C, eval₂_X]
              simp only [WG.coords, WG.line, Matrix.of_apply]
          _ = (∑ a : Fin n, ∑ b : Fin n,
                Polynomial.C (g.val i a * (1 : Matrix (Fin n) (Fin n) B) a b * g.inv b j)) +
              (∑ a : Fin n, ∑ b : Fin n,
                Polynomial.C (g.val i a * A a b * g.inv b j)) * Polynomial.X := by
              simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
              congr 1
              · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
                  rw [← map_mul]; congr 1; ring
              · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
                  rw [show Polynomial.C (g.val i a * g.inv b j) * (Polynomial.C (A a b) * Polynomial.X) =
                    (Polynomial.C (g.val i a * g.inv b j) * Polynomial.C (A a b)) * Polynomial.X by ring,
                    ← map_mul]; congr 2; ring
          _ = Polynomial.C (∑ a, ∑ b, g.val i a * (1 : Matrix (Fin n) (Fin n) B) a b * g.inv b j) +
              Polynomial.C (∑ a, ∑ b, g.val i a * A a b * g.inv b j) * Polynomial.X := by
              rw [map_sum, map_sum]; simp_rw [map_sum]
      rw [hlhs, hrhs]
    change (MvPolynomial.eval₂ Polynomial.C (WG.coords (WG.line A')) f).coeff 1 = 0
    rw [hline]; exact hcoeff
  have hex : ∃ i j : Fin n, A' i j ≠ 0 := by
    by_contra! h; exact hA'ne (Matrix.ext h)
  obtain ⟨i, j, hij⟩ := hex
  have hwt (z : TcV.X r) : TcV.pair (w i - w j) (φ z) = TcV.pair d.1 z := by
    have hdeg (c : Bˣ) : c ^ (degree w (φ z) i - degree w (φ z) j) = c ^ TcV.pair d.1 z := by
      have hA_conj : WY.pt (degree w z) c * A * (WY.pt (degree w z) c)⁻¹ =
          ((c ^ TcV.pair d.1 z : Bˣ) : B) • A := by
        rw [show (WY.pt (degree w z) c)⁻¹ = WY.pt (degree w z) c⁻¹ by
          rw [Matrix.inv_eq_right_inv]; ext a b'
          simp only [WY.pt, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
          split_ifs
          · rw [inv_zpow c, ← Units.val_mul, mul_inv_cancel, Units.val_one]
          · rfl]
        ext a b'
        simp only [WY.pt, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]
        by_cases hab : A a b' = 0
        · simp [hab]
        · have hw := hpin.2.1 a b' hab
          have hp : degree w z a - degree w z b' = TcV.pair d.1 z := by
            rw [← hw]; simp [degree, pair_sub_l]
          rw [← hp, zpow_sub c, Units.val_mul, inv_zpow c]
          ring
      have hconj' : WY.pt (degree w (φ z)) c * A' * (WY.pt (degree w (φ z)) c)⁻¹ =
          ((c ^ TcV.pair d.1 z : Bˣ) : B) • A' := by
        rw [← hφ z c]
        have hinv : (g.val * WY.pt (degree w z) c * g.inv)⁻¹ =
            g.val * (WY.pt (degree w z) c)⁻¹ * g.inv := by
          rw [Matrix.inv_eq_right_inv]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc g.inv g.val, g.inv_val, Matrix.one_mul,
            ← Matrix.mul_assoc (WY.pt (degree w z) c),
            Matrix.mul_nonsing_inv _ (by
              rw [WY.pt, Matrix.det_diagonal, isUnit_iff_ne_zero]
              exact Finset.prod_ne_zero_iff.mpr fun k _ => (c ^ degree w z k).ne_zero),
            Matrix.one_mul, g.val_inv]
        rw [hinv]
        calc g.val * WY.pt (degree w z) c * g.inv * (g.val * A * g.inv) *
              (g.val * (WY.pt (degree w z) c)⁻¹ * g.inv)
          = g.val * (WY.pt (degree w z) c * A * (WY.pt (degree w z) c)⁻¹) * g.inv := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc g.inv g.val, g.inv_val, Matrix.one_mul,
                ← Matrix.mul_assoc g.inv g.val, g.inv_val, Matrix.one_mul]
          _ = ((c ^ TcV.pair d.1 z : Bˣ) : B) • (g.val * A * g.inv) := by
              rw [hA_conj, Matrix.mul_smul, Matrix.smul_mul]
      have hentry := congrArg (fun M : Matrix (Fin n) (Fin n) B => M i j) hconj'
      rw [show (WY.pt (degree w (φ z)) c)⁻¹ = WY.pt (degree w (φ z)) c⁻¹ by
        rw [Matrix.inv_eq_right_inv]; ext a b'
        simp only [WY.pt, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
        split_ifs
        · rw [inv_zpow c, ← Units.val_mul, mul_inv_cancel, Units.val_one]
        · rfl] at hentry
      simp only [WY.pt, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply,
        smul_eq_mul] at hentry
      have hval := mul_right_cancel₀ hij (by simpa [mul_assoc, mul_comm, mul_left_comm] using hentry)
      exact Units.ext (by
        rw [zpow_sub c, Units.val_mul, Units.val_inv_eq_inv_val,
          Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val]
        exact hval)
    have h1 := zpow_unique hdeg
    simpa [degree, pair_sub_l] using h1
  have hne : i ≠ j := by
    intro he; subst he
    obtain ⟨a, ha, hwa⟩ := RPar.Roots.pinEntry hpin
    have : d.1 = 0 := funext fun m => by
      have := hwt (Pi.single m 1)
      simp [TcV.pair, Pi.single_apply] at this
      exact this.symm
    have h2 := hm.2.2.2.2.2.2 d.1 d.2 |>.mp hd |>.2.1
    simp [this, TcV.pair] at h2
  obtain ⟨c', hc'⟩ := RPar.Roots.witness hm hlieA' hne hij
  exact ⟨(w i - w j, c'), hc', hwt⟩

end NormalizerAction

section RadicalSpec
variable {n r : ℕ} {B : Type} [Field B] [IsAlgClosed B]
variable {G : Subgroup (Matrix (Fin n) (Fin n) B)ˣ}
variable {w : Fin n → TcV.X r} {D : Finset (TcV.X r × TcV.X r)} {h : TcV.X r}

lemma weylIP_pair_prod_lt_four (hm : Shape G w D) (h2 : Two D)
    (huniq : ∀ d ∈ D, ∀ e ∈ D, (d.1 = e.1 ∨ d.2 = e.2) → d = e)
    (hno2 : ∀ d ∈ D, ∀ e ∈ D, e.1 ≠ (2 : ℤ) • d.1 ∧ e.2 ≠ (2 : ℤ) • d.2)
    {s t : TcV.X r × TcV.X r} (hsD : s ∈ D) (htD : t ∈ D) (hne : s ≠ t)
    (hpos : 0 < TcV.pair s.1 t.2) (hs_neg : s.1 ≠ -t.1) :
    TcV.pair s.1 t.2 * TcV.pair t.1 s.2 < 4 := by
  have hs0 : s.1 ≠ 0 := fun e => by have := h2 s hsD; simp [e, TcV.pair] at this
  have ht0 : t.1 ≠ 0 := fun e => by have := h2 t htD; simp [e, TcV.pair] at this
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
    have hc_pos : 0 < c := by
      have : (0 : ℝ) < (TcV.pair s.1 t.2 : ℝ) := Int.cast_pos.mpr hpos; linarith
    have hl_pos : 0 < TcV.pair t.1 s.2 := by nlinarith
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
  have e1 := weylIP_pair hm htD (h2 t htD) s.1
  have e2 := weylIP_pair hm hsD (h2 s hsD) t.1
  rw [weylIP_comm hm t.1 s.1] at e2
  have hR : (TcV.pair s.1 t.2 * TcV.pair t.1 s.2 : ℝ) < 4 := by
    have hmul : (TcV.pair s.1 t.2 : ℝ) * (TcV.pair t.1 s.2 : ℝ) *
        (weylIP hm s.1 s.1 * weylIP hm t.1 t.1) = 4 * weylIP hm s.1 t.1 ^ 2 := by
      have h := congrArg₂ (· * ·) e1 e2; linarith
    have hpp : 0 < weylIP hm s.1 s.1 * weylIP hm t.1 t.1 := mul_pos (weylIP_pos hm hs0) (weylIP_pos hm ht0)
    nlinarith [hmul, hcs, hpp]
  exact_mod_cast hR

lemma simple_refl_pos (hm : Shape G w D) (hrefl : Refl D) (h2 : Two D)
    (huniq : ∀ d ∈ D, ∀ e ∈ D, (d.1 = e.1 ∨ d.2 = e.2) → d = e)
    (hno2 : ∀ d ∈ D, ∀ e ∈ D, e.1 ≠ (2 : ℤ) • d.1 ∧ e.2 ≠ (2 : ℤ) • d.2)
    {b t : TcV.X r} (ht_reg : Reg D t)
    {d a : TcV.X r × TcV.X r}
    (hdD : d ∈ D) (hdb : TcV.pair d.1 b = 0) (hdt : 0 < TcV.pair d.1 t)
    (hd_simp : ∀ u ∈ D, TcV.pair u.1 b = 0 → 0 < TcV.pair u.1 t →
      ∀ v ∈ D, TcV.pair v.1 b = 0 → 0 < TcV.pair v.1 t → d.1 ≠ u.1 + v.1)
    (haD : a ∈ D) (hab : TcV.pair a.1 b = 0) (hat : 0 < TcV.pair a.1 t) (hne : a ≠ d) :
    0 < TcV.pair (refX d a.1) t := by
  let M' : ℤ := 1 + ∑ x ∈ D, |TcV.pair x.1 t|
  have hM'bd : ∀ x ∈ D, |TcV.pair x.1 t| < M' := fun x hx => by
    have := Finset.single_le_sum (fun y _ => abs_nonneg (TcV.pair y.1 t)) hx; omega
  have hM'pos : 0 < M' := by
    have : 0 ≤ ∑ x ∈ D, |TcV.pair x.1 t| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    omega
  let t1 : TcV.X r := M' • b + t
  have ht1p (x : TcV.X r × TcV.X r) : TcV.pair x.1 t1 = M' * TcV.pair x.1 b + TcV.pair x.1 t := by
    simp only [t1, pair_add_r, pair_smul_r]
  have ht1_reg : Reg D t1 := fun x hx => by
    rw [ht1p]
    by_cases hxb : TcV.pair x.1 b = 0
    · simpa [hxb] using ht_reg x hx
    · have hbd := hM'bd x hx
      have hge : M' ≤ |M' * TcV.pair x.1 b| := by
        rw [abs_mul, abs_of_pos hM'pos]
        calc M' = M' * 1 := (mul_one M').symm
          _ ≤ M' * |TcV.pair x.1 b| := mul_le_mul_of_nonneg_left (Int.one_le_abs hxb) hM'pos.le
      intro h0
      have : |M' * TcV.pair x.1 b| = |TcV.pair x.1 t| := by
        rw [eq_neg_of_add_eq_zero_left h0, abs_neg]
      omega
  let pos1 := D.filter fun x => 0 < TcV.pair x.1 t1
  let S1 := pos1.filter fun x => ∀ u ∈ pos1, ∀ v ∈ pos1, x.1 ≠ u.1 + v.1
  have hpos_in (x : TcV.X r × TcV.X r) (hxD : x ∈ D) (hxb : TcV.pair x.1 b = 0)
      (hxt : 0 < TcV.pair x.1 t) : x ∈ pos1 :=
    Finset.mem_filter.mpr ⟨hxD, by rw [ht1p, hxb, mul_zero, zero_add]; exact hxt⟩
  have hnn_b (u : TcV.X r × TcV.X r) (hu : u ∈ pos1) : 0 ≤ TcV.pair u.1 b := by
    have hup := (Finset.mem_filter.mp hu).2
    by_contra! hlt; rw [ht1p] at hup
    have hbd := hM'bd u (Finset.mem_filter.mp hu).1
    have hle : M' * TcV.pair u.1 b ≤ -M' := by
      calc M' * TcV.pair u.1 b ≤ M' * (-1) := mul_le_mul_of_nonneg_left (by omega) hM'pos.le
        _ = -M' := by ring
    have := le_abs_self (TcV.pair u.1 t); omega
  have hd_S1 : d ∈ S1 := by
    refine Finset.mem_filter.mpr ⟨hpos_in d hdD hdb hdt, fun u hu v hv heq => ?_⟩
    have hub := hnn_b u hu; have hvb := hnn_b v hv
    have hsum : TcV.pair u.1 b + TcV.pair v.1 b = 0 := by rw [← pair_add_l, ← heq, hdb]
    have hu0 : TcV.pair u.1 b = 0 := by omega
    have hv0 : TcV.pair v.1 b = 0 := by omega
    have hup := (Finset.mem_filter.mp hu).2; rw [ht1p, hu0, mul_zero, zero_add] at hup
    have hvp := (Finset.mem_filter.mp hv).2; rw [ht1p, hv0, mul_zero, zero_add] at hvp
    exact hd_simp u (Finset.mem_filter.mp hu).1 hu0 hup
      v (Finset.mem_filter.mp hv).1 hv0 hvp heq
  obtain ⟨c, _, _, hca⟩ := pos_sum_simple ht1_reg (hpos_in a haD hab hat)
  have hca' : a.1 = ∑ s ∈ S1, (c s : ℤ) • s.1 := by
    refine hca.trans (Finset.sum_congr ?_ fun _ _ => rfl)
    ext x; simp [S1, pos1]
  have hne_s : ∃ s ∈ S1, s ≠ d ∧ 0 < c s := by
    by_contra! hall
    have heq : a.1 = (c d : ℤ) • d.1 := by
      rw [hca', Finset.sum_eq_single d]
      · intro s hs hsd; simp [Nat.eq_zero_of_le_zero (hall s hs hsd)]
      · intro h; exact absurd hd_S1 h
    have hcd_pos : 0 < c d := by
      by_contra! h0
      rw [Nat.eq_zero_of_le_zero h0, Nat.cast_zero, zero_smul] at heq
      have := h2 a haD; simp [heq, TcV.pair] at this
    have hlp := congrArg (fun x => TcV.pair x a.2) heq
    rw [pair_smul_l, h2 a haD] at hlp
    have hdvd : c d ≤ 2 := by
      have hda_ne : TcV.pair d.1 a.2 ≠ 0 := fun h0 => by rw [h0, mul_zero] at hlp; omega
      have hda_pos : 0 < TcV.pair d.1 a.2 := by nlinarith
      nlinarith
    have hcd12 : c d = 1 ∨ c d = 2 := by omega
    rcases hcd12 with h1 | h2'
    · rw [h1, Nat.cast_one, one_smul] at heq
      exact hne (huniq a haD d hdD (Or.inl heq))
    · rw [h2', Nat.cast_ofNat] at heq
      exact (hno2 d hdD a haD).1 heq
  obtain ⟨s0, hs0S, hs0ne, hcs0⟩ := hne_s
  have hrefD : (refX d a.1, a.2 - TcV.pair d.1 a.2 • d.2) ∈ D := hrefl d hdD a haD
  have hrefb : TcV.pair (refX d a.1) b = 0 := by
    simp only [refX, pair_sub_l, pair_smul_l, hab, hdb]; ring
  rcases lt_or_gt_of_ne (ht_reg _ hrefD) with hneg | hpos
  · exfalso
    dsimp only at hneg
    have hneg_mem : (-refX d a.1, -(a.2 - TcV.pair d.1 a.2 • d.2)) ∈ pos1 :=
      hpos_in _ (negative hrefl h2 hrefD) (by rw [pneg, hrefb, neg_zero]) (by rw [pneg]; omega)
    obtain ⟨c', _, _, hcr⟩ := pos_sum_simple ht1_reg hneg_mem
    have hcr' : -refX d a.1 = ∑ s ∈ S1, (c' s : ℤ) • s.1 := by
      refine hcr.trans (Finset.sum_congr ?_ fun _ _ => rfl)
      ext x; simp [S1, pos1]
    have hsum0 : ∑ s ∈ S1, (((c s + c' s : ℤ) - if s = d then TcV.pair a.1 d.2 else 0) : ℝ) •
        (fun j => (s.1 j : ℝ)) = 0 := by
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have h1 := congrFun hca' j
      have h2' := congrFun hcr' j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, refX, Pi.sub_apply,
        Pi.neg_apply] at h1 h2'
      have hcomb : ∑ s ∈ S1, ((c s + c' s : ℤ) - if s = d then TcV.pair a.1 d.2 else 0) * s.1 j = 0 := by
        simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ite_mul, zero_mul, Finset.sum_ite_eq', hd_S1, ↓reduceIte]
        rw [h1.symm, h2'.symm]; ring
      exact_mod_cast hcomb
    have hli : LinearIndependent ℝ (fun s : S1 => fun j => (s.val.1 j : ℝ)) := by
      have hsub := simple_lin_indep hm hrefl h2 huniq hno2 ht1_reg
      let pos1' := D.filter fun x => 0 < TcV.pair x.1 t1
      have heq_mem : ∀ s : S1, s.val ∈ pos1'.filter (fun x =>
          ∀ u ∈ pos1', ∀ v ∈ pos1', x.1 ≠ u.1 + v.1) := fun s => by
        obtain ⟨hp, hns⟩ := Finset.mem_filter.mp s.property
        exact Finset.mem_filter.mpr ⟨hp, hns⟩
      exact hsub.comp (fun s : S1 => ⟨s.val, heq_mem s⟩)
        (fun _ _ h => Subtype.ext (congrArg Subtype.val h))
    have hsum_coe : ∑ s : S1, (((c s.val + c' s.val : ℤ) -
        if s.val = d then TcV.pair a.1 d.2 else 0) : ℝ) • (fun j => (s.val.1 j : ℝ)) = 0 :=
      (Finset.sum_coe_sort S1 (fun s => (((c s + c' s : ℤ) -
        if s = d then TcV.pair a.1 d.2 else 0) : ℝ) • (fun j => (s.1 j : ℝ)))).trans hsum0
    have hzero := (Fintype.linearIndependent_iff.mp hli)
      (fun s => (((c s.val + c' s.val : ℤ) - if s.val = d then TcV.pair a.1 d.2 else 0) : ℝ))
      hsum_coe ⟨s0, hs0S⟩
    simp only [hs0ne, ↓reduceIte, sub_zero] at hzero
    have hR : ((c s0 + c' s0 : ℕ) : ℝ) = 0 := by
      simpa [Int.cast_add, Int.cast_natCast] using hzero
    have hZ : c s0 + c' s0 = 0 := Nat.cast_eq_zero.mp hR
    omega
  · exact hpos

private lemma exists_longest_levi (hm : Shape G w D) (hrefl : Refl D) (h2 : Two D)
    (huniq : ∀ d ∈ D, ∀ e ∈ D, (d.1 = e.1 ∨ d.2 = e.2) → d = e)
    (hno2 : ∀ d ∈ D, ∀ e ∈ D, e.1 ≠ (2 : ℤ) • d.1 ∧ e.2 ≠ (2 : ℤ) • d.2)
    (b t0 : TcV.X r) (ht0_reg : Reg D t0) :
    ∃ (g0 : (Matrix (Fin n) (Fin n) B)ˣ) (t1 : TcV.X r),
      g0 ∈ leviSub G (degree w b) ∧
      (∀ c : Bˣ, g0.val * WY.pt (degree w t0) c * g0.inv = WY.pt (degree w t1) c) ∧
      (∀ d ∈ D, TcV.pair d.1 b = 0 → 0 < TcV.pair d.1 t0 → TcV.pair d.1 t1 < 0) := by
  let L0 := leviSub G (degree w b)
  let posL : Finset (TcV.X r × TcV.X r) :=
    D.filter fun d => TcV.pair d.1 b = 0 ∧ 0 < TcV.pair d.1 t0
  let NL0 := {g : (Matrix (Fin n) (Fin n) B)ˣ // g ∈ L0 ∧ WY.normal (TcV.pts G) g.val}
  have hnorm_of_g (g : NL0) : ∀ z : TcV.X r,
      ∃ z' : TcV.X r, ∀ c : Bˣ, g.val.val * WY.pt (degree w z) c * g.val.inv = WY.pt (degree w z') c :=
    normal_co_X hm g.property.2
  let tOf (g : NL0) : TcV.X r := (hnorm_of_g g t0).choose
  have htOf (g : NL0) (c : Bˣ) :
      g.val.val * WY.pt (degree w t0) c * g.val.inv = WY.pt (degree w (tOf g)) c :=
    (hnorm_of_g g t0).choose_spec c
  have hrange_fin : (Set.range tOf).Finite := by
    let _ : Finite ↥(WY.WG (TcV.gd G)) := wg_finite (TcV.gd G)
    apply Set.Finite.of_finite_image _ (degreeInj hm.2.2.2.1).injOn
    refine (Set.finite_range (fun σ : ↥(WY.WG (TcV.gd G)) => (WY.act σ ⟨degree w t0, hm.co t0⟩).val)).subset ?_
    rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
    let σg : ↥(WY.WG (TcV.gd G)) := ⟨WY.onT (TcV.gd G) ⟨g.val.val, g.property.2⟩, ⟨⟨g.val.val, g.property.2⟩, rfl⟩⟩
    refine ⟨σg, funext fun i => ?_⟩
    change (WY.act σg ⟨degree w t0, hm.co t0⟩).val i = degree w (tOf g) i
    refine zpow_unique (B := B) fun c => Units.ext ?_
    have hc := WY.coord_pt σg ⟨degree w t0, hm.co t0⟩ c
    have hc' : g.val.val * WY.pt (degree w t0) c * g.val.val⁻¹ =
        WY.pt (WY.act σg ⟨degree w t0, hm.co t0⟩).val c := hc
    rw [show g.val.val⁻¹ = g.val.inv from TcV.un_inv g.val, htOf g c] at hc'
    simpa [WY.pt] using congrArg (fun M : Matrix (Fin n) (Fin n) B => M i i) hc'.symm
  let scores : Finset ℕ := hrange_fin.toFinset.image fun t =>
    (posL.filter fun d => TcV.pair d.1 t < 0).card
  have hscores_ne : scores.Nonempty := by
    have h1 : (1 : (Matrix (Fin n) (Fin n) B)ˣ) ∈ L0 ∧ WY.normal (TcV.pts G) (1 : Matrix (Fin n) (Fin n) B) :=
      ⟨L0.one_mem, ⟨(TcV.gd G).one, fun _ h => by simpa using h, fun _ h => by simpa using h⟩⟩
    exact ⟨_, Finset.mem_image.mpr ⟨tOf ⟨1, h1⟩, hrange_fin.mem_toFinset.mpr ⟨⟨1, h1⟩, rfl⟩, rfl⟩⟩
  let maxS := scores.max' hscores_ne
  obtain ⟨t0', ht0'_mem, hmax_eq⟩ := Finset.mem_image.mp (Finset.max'_mem scores hscores_ne)
  obtain ⟨g0, rfl⟩ := hrange_fin.mem_toFinset.mp ht0'_mem
  have hmax : ∀ g : NL0, (posL.filter fun d => TcV.pair d.1 (tOf g) < 0).card ≤
      (posL.filter fun d => TcV.pair d.1 (tOf g0) < 0).card := fun g =>
    hmax_eq.symm ▸ Finset.le_max' scores _
      (Finset.mem_image.mpr ⟨tOf g, hrange_fin.mem_toFinset.mpr ⟨g, rfl⟩, rfl⟩)
  -- Helper: tOf preserves b (since g ∈ L0 commutes with WY.pt (deg b) c)
  have hL0_comm_b (g : (Matrix (Fin n) (Fin n) B)ˣ) (hg : g ∈ L0) (c : Bˣ) :
      g.val * WY.pt (degree w b) c * g.inv = WY.pt (degree w b) c := by
    have hc : g.val * WY.pt (degree w b) c = WY.pt (degree w b) c * g.val := by
      ext i j; simp only [WY.pt, Matrix.mul_diagonal, Matrix.diagonal_mul]
      by_cases he : degree w b i = degree w b j
      · rw [he]; ring
      · rw [hg.2 i j he]; simp
    rw [hc, Matrix.mul_assoc, g.val_inv, Matrix.mul_one]
  -- Prove Reg D (tOf g0) and ∀ d ∈ posL, pair d.1 (tOf g0) < 0
  have hreg_g (g : NL0) : Reg D (tOf g) := by
    intro d hd
    let φ (z : TcV.X r) : TcV.X r := (hnorm_of_g g z).choose
    have hφ (z : TcV.X r) (c : Bˣ) :
        g.val.val * WY.pt (degree w z) c * g.val.inv = WY.pt (degree w (φ z)) c :=
      (hnorm_of_g g z).choose_spec c
    have hg_inv : WY.normal (TcV.pts G) g.val⁻¹.val := by
      rw [show g.val⁻¹.val = g.val.val⁻¹ from (TcV.un_inv g.val).symm]
      exact (TcV.gd G).norm_inv g.property.2
    let ψ (z : TcV.X r) : TcV.X r := (normal_co_X hm hg_inv z).choose
    have hψ (z : TcV.X r) (c : Bˣ) :
        g.val.inv * WY.pt (degree w z) c * g.val.val = WY.pt (degree w (ψ z)) c :=
      (normal_co_X hm hg_inv z).choose_spec c
    have hφψ (z : TcV.X r) : φ (ψ z) = z := deg_eq_of_pt_eq hm fun c => by
      rw [← hφ (ψ z) c, ← hψ z c]
      calc g.val.val * (g.val.inv * WY.pt (degree w z) c * g.val.val) * g.val.inv
        = (g.val.val * g.val.inv) * WY.pt (degree w z) c * (g.val.val * g.val.inv) := by
            simp only [Matrix.mul_assoc]
        _ = WY.pt (degree w z) c := by rw [g.val.val_inv, Matrix.one_mul, Matrix.mul_one]
    obtain ⟨d', hd', hd'p⟩ := normal_map_root hm hg_inv hψ hd
    have heq := hd'p (φ t0)
    rw [show ψ (φ t0) = t0 from deg_eq_of_pt_eq hm fun c => by
      rw [← hψ (φ t0) c, ← hφ t0 c]
      calc g.val.inv * (g.val.val * WY.pt (degree w t0) c * g.val.inv) * g.val.val
        = (g.val.inv * g.val.val) * WY.pt (degree w t0) c * (g.val.inv * g.val.val) := by
            simp only [Matrix.mul_assoc]
        _ = WY.pt (degree w t0) c := by rw [g.val.inv_val, Matrix.one_mul, Matrix.mul_one]] at heq
    rw [show tOf g = φ t0 from rfl, ← heq]
    exact ht0_reg d' hd'
  have hall_neg : ∀ d ∈ posL, TcV.pair d.1 (tOf g0) < 0 := by
    by_contra! hex
    let bad := posL.filter fun d => 0 ≤ TcV.pair d.1 (tOf g0)
    have hbad_ne : bad.Nonempty := by
      obtain ⟨d, hd, hnn⟩ := hex
      exact ⟨d, Finset.mem_filter.mpr ⟨hd, hnn⟩⟩
    let minVal := (bad.image fun d => TcV.pair d.1 (tOf g0)).min' (hbad_ne.image _)
    obtain ⟨d, hd_bad, hd_min⟩ := Finset.mem_image.mp
      (Finset.min'_mem (bad.image fun d => TcV.pair d.1 (tOf g0)) (hbad_ne.image _))
    have hd_posL : d ∈ posL := (Finset.mem_filter.mp hd_bad).1
    have hdD : d ∈ D := (Finset.mem_filter.mp hd_posL).1
    have hdb : TcV.pair d.1 b = 0 := (Finset.mem_filter.mp hd_posL).2.1
    have hdt0 : 0 < TcV.pair d.1 t0 := (Finset.mem_filter.mp hd_posL).2.2
    have hdt' : 0 < TcV.pair d.1 (tOf g0) :=
      lt_of_le_of_ne (Finset.mem_filter.mp hd_bad).2 (hreg_g g0 d hdD).symm
    let posL' := D.filter fun f => TcV.pair f.1 b = 0 ∧ 0 < TcV.pair f.1 (tOf g0)
    have hd_simp : ∀ u ∈ posL', ∀ v ∈ posL', d.1 ≠ u.1 + v.1 := by
      intro u hu v hv heq
      have hup := (Finset.mem_filter.mp hu).2.2
      have hvp := (Finset.mem_filter.mp hv).2.2
      have hsum : TcV.pair d.1 (tOf g0) = TcV.pair u.1 (tOf g0) + TcV.pair v.1 (tOf g0) := by
        rw [heq, pair_add_l]
      have hu_lt : u ∉ posL := fun h => by
        have hmin := Finset.min'_le (bad.image fun d => TcV.pair d.1 (tOf g0)) _
          (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨h, hup.le⟩, rfl⟩)
        change minVal ≤ TcV.pair u.1 (tOf g0) at hmin
        have hd_min' : TcV.pair d.1 (tOf g0) = minVal := hd_min
        rw [hd_min'] at hsum; omega
      have hv_lt : v ∉ posL := fun h => by
        have hmin := Finset.min'_le (bad.image fun d => TcV.pair d.1 (tOf g0)) _
          (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨h, hvp.le⟩, rfl⟩)
        change minVal ≤ TcV.pair v.1 (tOf g0) at hmin
        have hd_min' : TcV.pair d.1 (tOf g0) = minVal := hd_min
        rw [hd_min'] at hsum; omega
      have hun : TcV.pair u.1 t0 < 0 := lt_of_not_ge fun hge =>
        hu_lt (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2.1,
          lt_of_le_of_ne hge (ht0_reg u (Finset.mem_filter.mp hu).1).symm⟩)
      have hvn : TcV.pair v.1 t0 < 0 := lt_of_not_ge fun hge =>
        hv_lt (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1, (Finset.mem_filter.mp hv).2.1,
          lt_of_le_of_ne hge (ht0_reg v (Finset.mem_filter.mp hv).1).symm⟩)
      have : TcV.pair d.1 t0 = TcV.pair u.1 t0 + TcV.pair v.1 t0 := by
        rw [heq, pair_add_l]
      omega
    -- Get reflection element gd ∈ G; since pair d.1 b = 0, gd ∈ L0 and gd ∈ N_G(T)!
    obtain ⟨_, h2d, gd, hgdG, hconj⟩ := (hm.2.2.2.2.2.2 d.1 d.2).mp hdD
    let refCo : TcV.X r → TcV.X r := fun z => z - TcV.pair d.1 z • d.2
    have hTgd (z : TcV.X r) (c : Bˣ) :
        gd.val * WY.pt (degree w z) c * gd.inv = WY.pt (degree w (refCo z)) c := by
      rw [← RPar.Roots.Tpow w c z, ← RPar.Roots.Tpow w c (refCo z), hconj]
      congr 1; funext m
      have h1 : TcV.ev (fun j => c ^ z j) d.1 = c ^ TcV.pair d.1 z := by
        unfold TcV.ev TcV.pair; simp_rw [← zpow_mul c]; rw [prod_zpow_sum]
        exact congrArg (c ^ ·) (Finset.sum_congr rfl fun j _ => mul_comm _ _)
      rw [h1, ← zpow_mul c, div_eq_mul_inv, ← zpow_neg c, ← zpow_add c, ← sub_eq_add_neg]; rfl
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
            simp only [div_zpow, Finset.prod_div_distrib, ← zpow_mul (TcV.ev t d.1)]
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
    have hgd_L0 : gd ∈ L0 := by
      refine ⟨hgdG, fun i j hne => ?_⟩
      by_contra hij
      have hdeg (c : Bˣ) : c ^ degree w b i = c ^ degree w b j := by
        have hc : gd.val * WY.pt (degree w b) c = WY.pt (degree w b) c * gd.val := by
          have := congrArg (· * gd.val) (hTgd b c)
          simpa [refCo, hdb, Matrix.mul_assoc, gd.inv_val, Matrix.mul_one] using this
        have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) B => M i j) hc
        simp only [WY.pt, Matrix.mul_diagonal, Matrix.diagonal_mul] at h1
        exact Units.ext (mul_right_cancel₀ hij (by simpa [mul_comm] using h1.symm))
      exact hne (zpow_unique hdeg)
    let g1 : NL0 := ⟨gd * g0.val, L0.mul_mem hgd_L0 g0.property.1,
      (TcV.gd G).norm_mul hgd_norm g0.property.2⟩
    have ht1 : tOf g1 = refCo (tOf g0) := deg_eq_of_pt_eq hm fun c => by
      rw [← htOf g1 c, ← hTgd (tOf g0) c, ← htOf g0 c]
      have hinv : (gd * g0.val).inv = g0.val.inv * gd.inv :=
        congrArg Units.val (show (gd * g0.val)⁻¹ = g0.val⁻¹ * gd⁻¹ by group)
      change (gd.val * g0.val.val) * WY.pt (degree w t0) c * (gd * g0.val).inv = _
      rw [hinv]; simp only [Matrix.mul_assoc]
    -- Show refCo preserves sign on every f ∈ posL \ {d}, and flips d!
    have hsub : posL.filter (fun f => TcV.pair f.1 (tOf g0) < 0) ⊂
        posL.filter (fun f => TcV.pair f.1 (tOf g1) < 0) := by
      refine Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨d, Finset.mem_filter.mpr ⟨hd_posL, by
        rw [ht1]; simp only [refCo, pair_sub_r, pair_smul_r, h2d]; omega⟩, by
        simp [not_lt.mpr hdt'.le]⟩
      intro f hf
      have hfP : f ∈ posL := (Finset.mem_filter.mp hf).1
      have hfn : TcV.pair f.1 (tOf g0) < 0 := (Finset.mem_filter.mp hf).2
      refine Finset.mem_filter.mpr ⟨hfP, ?_⟩
      rw [ht1]
      have hneg_f : (-f.1, -f.2) ∈ posL' := Finset.mem_filter.mpr
        ⟨negative hrefl h2 (Finset.mem_filter.mp hfP).1,
         by rw [pneg, (Finset.mem_filter.mp hfP).2.1, neg_zero],
         by rw [pneg]; omega⟩
      have hfD : f ∈ D := (Finset.mem_filter.mp hfP).1
      have hfb : TcV.pair f.1 b = 0 := (Finset.mem_filter.mp hfP).2.1
      have hft0 : 0 < TcV.pair f.1 t0 := (Finset.mem_filter.mp hfP).2.2
      have hne_df : (-f.1, -f.2) ≠ d := fun he => by
        have := congrArg (fun x => TcV.pair x.1 t0) he
        rw [pneg] at this; linarith
      have hd_simp' : ∀ u ∈ D, TcV.pair u.1 b = 0 → 0 < TcV.pair u.1 (tOf g0) →
          ∀ v ∈ D, TcV.pair v.1 b = 0 → 0 < TcV.pair v.1 (tOf g0) → d.1 ≠ u.1 + v.1 :=
        fun u huD hub hut v hvD hvb hvt =>
          hd_simp u (Finset.mem_filter.mpr ⟨huD, hub, hut⟩)
            v (Finset.mem_filter.mpr ⟨hvD, hvb, hvt⟩)
      have hnfD : (-f.1, -f.2) ∈ D := negative hrefl h2 hfD
      have hnfb : TcV.pair (-f.1, -f.2).1 b = 0 := by rw [pneg, hfb, neg_zero]
      have hnft : 0 < TcV.pair (-f.1, -f.2).1 (tOf g0) := by rw [pneg]; omega
      have hpos_ref : 0 < TcV.pair (refX d (-f.1)) (tOf g0) :=
        simple_refl_pos (b := b) (t := tOf g0) (d := d) (a := (-f.1, -f.2))
          hm hrefl h2 huniq hno2 (hreg_g g0) hdD hdb hdt' hd_simp' hnfD hnfb hnft hne_df
      have href_eq : TcV.pair (-f.1) (refCo (tOf g0)) = TcV.pair (refX d (-f.1)) (tOf g0) := by
        simp only [refCo, refX, pair_sub_r, pair_sub_l, pair_smul_r, pair_smul_l]
        ring
      have hneg_eq : TcV.pair (-f.1) (refCo (tOf g0)) = -TcV.pair f.1 (refCo (tOf g0)) :=
        pneg f.1 (refCo (tOf g0))
      rw [← href_eq, hneg_eq] at hpos_ref
      omega
    have := Finset.card_lt_card hsub
    have := hmax g1
    omega
  -- Now g0⁻¹ * B0 * g0 = parabSub G (deg (tOf g0)) contains U!
  exact ⟨g0.val, tOf g0, g0.property.1, htOf g0, fun d hdD hdb hdt0 =>
    hall_neg d (Finset.mem_filter.mpr ⟨hdD, hdb, hdt0⟩)⟩

lemma radical_spec (hm : Shape G w D) (hr : Reg D h) (hrefl : Refl D) (h2 : Two D)
    (huniq : ∀ d ∈ D, ∀ e ∈ D, (d.1 = e.1 ∨ d.2 = e.2) → d = e)
    (hno2 : ∀ d ∈ D, ∀ e ∈ D, e.1 ≠ (2 : ℤ) • d.1 ∧ e.2 ≠ (2 : ℤ) • d.2)
    {T : TorusChart r G} (ht : ∀ t, (T.t t).val = TcV.T w t) (b : TcV.X r) :
    let P0 := parabSub G (degree w b)
    let N0 := radSub G (degree w b)
    let unip := fun H : Subgroup (Matrix (Fin n) (Fin n) B)ˣ =>
      H ≤ P0 ∧ ZClosed H ∧ ZIrreducible H ∧ NormalIn H P0 ∧ ∀ x ∈ H, (x.val - 1) ^ n = 0
    unip N0 ∧ ∀ H, unip H → H ≤ N0 := by
  intro P0 N0 unip
  have hG := shape_geom hm
  refine ⟨⟨radSub_le_parabSub _, radSub_closed hG.1 _, radSub_irred (hm.co b),
    radSub_normal_parabSub _, fun _ hx => radSub_unip _ hx⟩, ?_⟩
  rintro H ⟨hHP, hHc, hHi, hHN, hHu⟩
  let e := degree w b
  let L0 := leviSub G e
  -- Projection hom π : P0 →* L0 via blockMat e
  have hblk_inv (x : (Matrix (Fin n) (Fin n) B)ˣ) (hx : x ∈ P0) :
      blockMat e x.val * blockMat e x.inv = 1 ∧ blockMat e x.inv * blockMat e x.val = 1 := by
    obtain ⟨y, _, hvy, hiy⟩ := blockMat_mem_G (hm.co b) hG.1 hx
    rw [← hvy, ← hiy]; exact ⟨y.val_inv, y.inv_val⟩
  let π : P0 →* (Matrix (Fin n) (Fin n) B)ˣ :=
    { toFun := fun x => ⟨blockMat e x.val.val, blockMat e x.val.inv,
        (hblk_inv x.val x.property).1, (hblk_inv x.val x.property).2⟩
      map_one' := Units.ext (blockMat_one e)
      map_mul' := fun x y => Units.ext (blockMat_mul e x.property.2 y.property.2) }
  have hπ_L0 (x : P0) : π x ∈ L0 := by
    obtain ⟨y, hy, hvy, _⟩ := blockMat_mem_G (hm.co b) hG.1 x.property
    exact (Units.ext hvy : y = π x) ▸ hy
  let U0 : Subgroup (Matrix (Fin n) (Fin n) B)ˣ := (H.subgroupOf P0).map π
  have hU0_L0 : U0 ≤ L0 := by rintro _ ⟨x, _, rfl⟩; exact hπ_L0 x
  have hU0_unip : ∀ u ∈ U0, (u.val - 1) ^ n = 0 := by
    rintro _ ⟨x, hxH, rfl⟩
    have hpow : ∀ k : ℕ, (blockMat e x.val.val - 1) ^ k = blockMat e ((x.val.val - 1) ^ k) := by
      intro k; induction k with
      | zero => exact (blockMat_one e).symm
      | succ k ih =>
        rw [pow_succ, ih, pow_succ]
        have h1 : blockMat e x.val.val - 1 = blockMat e (x.val.val - 1) := by
          ext i j; simp only [blockMat, Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply]
          by_cases he : e i = e j <;> by_cases hij : i = j
          · simp [he, hij]
          · simp [he, hij]
          · exact absurd (congrArg e hij) he
          · simp [he, hij]
        rw [h1]
        have hhi_step : WN.High e 0 (x.val.val - 1) := by
          have := (high_iff e _).mpr x.property.2
          intro i j hij; rw [Matrix.sub_apply, this i j hij,
            Matrix.one_apply_ne (fun eq => hij.ne (by rw [eq, sub_self])), sub_self]
        have hhi_pow : ∀ m : ℕ, WN.High e 0 ((x.val.val - 1) ^ m) := by
          intro m; induction m with
          | zero => exact highOne e
          | succ m ihm => rw [pow_succ]; simpa only [add_zero] using ihm.mul hhi_step
        have hhi1 : ∀ i j, e i < e j → ((x.val.val - 1) ^ k) i j = 0 := (high_iff e _).mp (hhi_pow k)
        have hhi2 : ∀ i j, e i < e j → (x.val.val - 1) i j = 0 := (high_iff e _).mp hhi_step
        exact (blockMat_mul e hhi1 hhi2).symm
    change (blockMat e x.val.val - 1) ^ n = 0
    rw [hpow, hHu x.val hxH]
    ext i j; simp [blockMat]
  have hU0_irred : ZIrreducible U0 := by
    rw [← conn_iff]
    intro f g hfg
    let blkV : TcV.Z n → MvPolynomial (TcV.Z n) B := fun z =>
      if e z.2.1 = e z.2.2 then X z else 0
    have hev (x : P0) (q : MvPolynomial (TcV.Z n) B) :
        eval (TcV.pt x.val.val x.val.inv) (bind₁ blkV q) =
          eval (TcV.pt (π x).val (π x).inv) q := by
      rw [ev_bind₁]; exact congrArg (fun g => eval g q) (funext fun ⟨t, i, j⟩ => by
      cases t <;> by_cases he : e i = e j <;> simp [blkV, TcV.pt, π, blockMat, he])
    have hm' : ∀ x ∈ H, eval (TcV.pt x.val x.inv) (bind₁ blkV f * bind₁ blkV g) = 0 := by
      intro x hx
      rw [← map_mul, hev ⟨x, hHP hx⟩]
      exact hfg (π ⟨x, hHP hx⟩) ⟨⟨x, hHP hx⟩, hx, rfl⟩
    rcases (conn_iff H).mpr hHi _ _ hm' with hf' | hg'
    · left; rintro _ ⟨x, hx, rfl⟩; rw [← hev x]; exact hf' x.val hx
    · right; rintro _ ⟨x, hx, rfl⟩; rw [← hev x]; exact hg' x.val hx
  let U := zclosure U0
  have hU_L0 : U ≤ L0 := zclosure_le_of_closed hU0_L0 (leviSub_closed hG.1 e)
  have hU_closed : ZClosed U := zclosure_closed U0
  have hU_irred : ZIrreducible U := zclosure_irred_of_irred hU0_irred
  have hU_unip : ∀ u ∈ U, (u.val - 1) ^ n = 0 := zclosure_unip_of_unip hU0_unip
  have hU_norm_L0 : NormalIn U L0 := zclosure_normal_of_normal hU0_L0 (leviSub_closed hG.1 e) (by
    rintro l hl _ ⟨x, hxH, rfl⟩
    have hlP : l ∈ P0 := ⟨hl.1, fun i j hij => hl.2 i j hij.ne⟩
    refine ⟨⟨l * x.val * l⁻¹, P0.mul_mem (P0.mul_mem hlP x.property) (P0.inv_mem hlP)⟩, hHN.2 l hlP x.val hxH, Units.ext ?_⟩
    change blockMat e (l.val * x.val.val * l.inv) = l.val * blockMat e x.val.val * l.inv
    have hli : ∀ i j, e i < e j → l.inv i j = 0 := by
      rw [show l.inv = l.val⁻¹ from (TcV.un_inv l).symm]
      exact (high_iff e _).mp (((high_iff e _).mpr hlP.2).inv l.isUnit)
    rw [blockMat_mul e ((high_iff e _).mp (((high_iff e _).mpr hlP.2).mul
          ((high_iff e _).mpr x.property.2))) hli,
        blockMat_mul e hlP.2 x.property.2]
    have hbl : blockMat e l.val = l.val := by
      ext i j; simp only [blockMat, Matrix.of_apply]
      split_ifs with he
      · rfl
      · exact (hl.2 i j he).symm
    have hbli : blockMat e l.inv = l.inv := by
      have hbl_inv : LiuWeyl.WG.block e l.inv := by
        rw [show l.inv = l.val⁻¹ from (TcV.un_inv l).symm]
        exact blk_inv hl.2 l.isUnit
      ext i j; simp only [blockMat, Matrix.of_apply]
      split_ifs with he
      · rfl
      · exact (hbl_inv i j he).symm
    rw [hbl, hbli])
  -- Get a Borel B0 = parabSub G (degree w t0) inside P0
  obtain ⟨t0, ht0_reg, href_bt0, hB0_le⟩ :
      ∃ t0 : TcV.X r, Reg D t0 ∧ Refines D b t0 ∧ parabSub G (degree w t0) ≤ P0 := by
    let M : ℤ := 1 + ∑ d ∈ D, |TcV.pair d.1 h|
    have hMbd : ∀ d ∈ D, |TcV.pair d.1 h| < M := fun d hd => by
      have := Finset.single_le_sum (fun x _ => abs_nonneg (TcV.pair x.1 h)) hd; omega
    have hMpos : 0 < M := by
      have hnn : 0 ≤ ∑ d ∈ D, |TcV.pair d.1 h| := Finset.sum_nonneg fun x _ => abs_nonneg _
      omega
    let t0 : TcV.X r := M • b + h
    have ht0p (d : TcV.X r × TcV.X r) : TcV.pair d.1 t0 = M * TcV.pair d.1 b + TcV.pair d.1 h := by
      simp only [t0, pair_add_r, pair_smul_r]
    have hreg : Reg D t0 := fun d hd => by
      rw [ht0p]
      by_cases hb0 : TcV.pair d.1 b = 0
      · simpa [hb0] using hr d hd
      · have hbd := hMbd d hd
        have hge : M ≤ |M * TcV.pair d.1 b| := by
          rw [abs_mul, abs_of_pos hMpos]
          calc M = M * 1 := (mul_one M).symm
            _ ≤ M * |TcV.pair d.1 b| := mul_le_mul_of_nonneg_left (Int.one_le_abs hb0) hMpos.le
        intro h0
        have : |M * TcV.pair d.1 b| = |TcV.pair d.1 h| := by
          rw [eq_neg_of_add_eq_zero_left h0, abs_neg]
        omega
    have href : Refines D b t0 := fun d hd hlt => by
      rw [ht0p]
      have hbd := hMbd d hd
      have hle : M * TcV.pair d.1 b ≤ -M := by
        calc M * TcV.pair d.1 b ≤ M * (-1) := mul_le_mul_of_nonneg_left (by omega) hMpos.le
          _ = -M := by ring
      have := le_abs_self (TcV.pair d.1 h)
      omega
    exact ⟨t0, hreg, href, fun x hx => ⟨hx.1, (high_iff _ _).mp
      (RPar.transferHigh (TcV.gd G) hm.irr hm.closed (hm.co t0) (hm.co b)
        (RPar.Roots.negIncl hm href) ⟨x, hx.1, rfl⟩ ((high_iff _ _).mpr hx.2))⟩⟩
  let B0 := parabSub G (degree w t0)
  have hB0 : IsBorelOf B0 G := std_borel_isBorel hm ht0_reg ht
  -- U is normal in B0? Wait: N0 * U is normalized by B0, so C := zclosure ((N0 ⊔ U) ⊔ B0)
  have hU_solv : Group.IsSolvable U := kolchin_solvable U hU_unip
  -- Prove U ≤ B0!
  have hU_le_B0 : U ≤ B0 := by
    let K := zclosure (N0 ⊔ U)
    have hK_P0 : K ≤ P0 := zclosure_le_of_closed
      (sup_le (radSub_le_parabSub e) (hU_L0.trans fun _ hx => ⟨hx.1, fun i j hij => hx.2 i j hij.ne⟩))
      (parabSub_closed hG.1 e)
    have hN0_norm_U : ∀ u ∈ U, ∀ y ∈ N0, u * y * u⁻¹ ∈ N0 := fun u hu y hy =>
      (radSub_normal_parabSub e).2 u ⟨(hU_L0 hu).1, fun i j hij => (hU_L0 hu).2 i j hij.ne⟩ y hy
    have hK_irred : ZIrreducible K := zclosure_mul_irred (radSub_irred (hm.co b)) hU_irred hN0_norm_U
    have hK_unip : ∀ x ∈ K, (x.val - 1) ^ n = 0 := by
      apply zclosure_unip_of_unip
      intro x hx
      have hblk_unip : (blockMat e x.val - 1) ^ n = 0 := by
        have hmemU : π ⟨x, by
            exact (sup_le (radSub_le_parabSub e)
              (hU_L0.trans fun _ hx => ⟨hx.1, fun i j hij => hx.2 i j hij.ne⟩)) hx⟩ ∈ U := by
          let pullU : Subgroup (Matrix (Fin n) (Fin n) B)ˣ :=
            { carrier := {y | ∃ hy : y ∈ P0, π ⟨y, hy⟩ ∈ U}
              one_mem' := ⟨P0.one_mem, by
                have h1 : π ⟨1, P0.one_mem⟩ = 1 := map_one π
                rw [h1]; exact U.one_mem⟩
              mul_mem' := fun ⟨hy1, hu1⟩ ⟨hy2, hu2⟩ =>
                ⟨P0.mul_mem hy1 hy2, by
                  have h1 : π ⟨_ * _, P0.mul_mem hy1 hy2⟩ = π ⟨_, hy1⟩ * π ⟨_, hy2⟩ :=
                    map_mul π ⟨_, hy1⟩ ⟨_, hy2⟩
                  rw [h1]; exact U.mul_mem hu1 hu2⟩
              inv_mem' := fun ⟨hy, hu⟩ =>
                ⟨P0.inv_mem hy, by
                  have h1 : π ⟨_⁻¹, P0.inv_mem hy⟩ = (π ⟨_, hy⟩)⁻¹ := map_inv π ⟨_, hy⟩
                  rw [h1]; exact U.inv_mem hu⟩ }
          have hle : N0 ⊔ U ≤ pullU := sup_le
            (fun y hy => ⟨radSub_le_parabSub e hy, by
              have h1 : π ⟨y, radSub_le_parabSub e hy⟩ = 1 := Units.ext (by
                ext i j
                change blockMat e y.val i j = (1 : Matrix (Fin n) (Fin n) B) i j
                simp only [blockMat, Matrix.of_apply]
                split_ifs with he
                · exact hy.2 i j he.le
                · exact (Matrix.one_apply_ne (fun eq => he (congrArg e eq))).symm)
              rw [h1]; exact U.one_mem⟩)
            (fun y hy => ⟨⟨(hU_L0 hy).1, fun i j hij => (hU_L0 hy).2 i j hij.ne⟩, by
              have h1 : π ⟨y, ⟨(hU_L0 hy).1, fun i j hij => (hU_L0 hy).2 i j hij.ne⟩⟩ = y := Units.ext (by
                ext i j
                change blockMat e y.val i j = y.val i j
                by_cases he : e i = e j <;> simp [blockMat, he, (hU_L0 hy).2 i j])
              rw [h1]; exact hy⟩)
          exact (hle hx).2
        exact hU_unip _ hmemU
      have hchar : (x.val - 1).charpoly = Polynomial.X ^ n := by
        have hroot : ∀ c : B, (x.val - 1).charpoly.eval c = 0 → c = 0 := by
          intro c hc
          have hbx : (blockMat e x.val - 1).charpoly = (x.val - 1).charpoly := by
            have hdet_eq (s : B) :
                (Matrix.scalar (Fin n) s - (blockMat e x.val - 1)).det =
                (Matrix.scalar (Fin n) s - (x.val - 1)).det := by
              rw [Matrix.det_apply, Matrix.det_apply]
              refine Finset.sum_congr rfl fun π _ => ?_
              congr 1
              by_cases hall : ∀ i : Fin n, e (π i) = e i
              · refine Finset.prod_congr rfl fun i _ => ?_
                simp [Matrix.scalar_apply, blockMat, hall i]
              · push Not at hall
                have hgt : ∃ i : Fin n, e (π i) < e i := by
                  by_contra! hle
                  have hsum : ∑ i : Fin n, e (π i) = ∑ i : Fin n, e i :=
                    Equiv.sum_comp π e
                  have heq := (Finset.sum_eq_sum_iff_of_le (fun i _ => hle i)).mp hsum.symm
                  obtain ⟨i, hi⟩ := hall
                  exact hi (heq i (Finset.mem_univ i)).symm
                obtain ⟨i, hi⟩ := hgt
                have hne : π i ≠ i := fun h => hi.ne (congrArg e h)
                have h1 : (Matrix.scalar (Fin n) s - (blockMat e x.val - 1)) (π i) i = 0 := by
                  simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply, hne,
                    blockMat, hi.ne]
                have h2 : (Matrix.scalar (Fin n) s - (x.val - 1)) (π i) i = 0 := by
                  have hxp : x.val (π i) i = 0 :=
                    (sup_le (radSub_le_parabSub e)
                      (hU_L0.trans fun _ hy => ⟨hy.1, fun a c h => hy.2 a c h.ne⟩) hx).2 (π i) i hi
                  simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply, hne, hxp]
                exact (Finset.prod_eq_zero (f := fun k => (Matrix.scalar (Fin n) s - (blockMat e x.val - 1)) (π k) k) (Finset.mem_univ i) h1).trans
                  (Finset.prod_eq_zero (f := fun k => (Matrix.scalar (Fin n) s - (x.val - 1)) (π k) k) (Finset.mem_univ i) h2).symm
            have hev_eq : ∀ s : B, (blockMat e x.val - 1).charpoly.eval s =
                (x.val - 1).charpoly.eval s := fun s => by
              rw [Matrix.eval_charpoly, Matrix.eval_charpoly, hdet_eq s]
            exact Polynomial.eq_of_infinite_eval_eq _ _ (Set.infinite_univ.mono fun s _ => hev_eq s)
          rw [← hbx] at hc
          have hdet : ((blockMat e x.val - 1) - c • 1).det = 0 := by
            have hev := Matrix.eval_charpoly (blockMat e x.val - 1) c
            rw [hc] at hev
            have hneg : (blockMat e x.val - 1) - c • 1 =
                -(Matrix.scalar (Fin n) c - (blockMat e x.val - 1)) := by
              ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
            rw [hneg, Matrix.det_neg, ← hev, mul_zero]
          obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
          have hv' : (blockMat e x.val - 1).mulVec v = c • v := sub_eq_zero.mp (by
            simpa [Matrix.sub_mulVec, Matrix.smul_mulVec] using hv)
          have hpow : ∀ k : ℕ, ((blockMat e x.val - 1) ^ k).mulVec v = (c ^ k) • v := by
            intro k; induction k with
            | zero => simp
            | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hv', Matrix.mulVec_smul, ih,
                smul_smul, pow_succ, mul_comm]
          have hn := hpow n
          rw [hblk_unip, Matrix.zero_mulVec] at hn
          exact eq_zero_of_pow_eq_zero ((smul_eq_zero.mp hn.symm).resolve_right hv0)
        have hspl : (x.val - 1).charpoly.Splits := IsAlgClosed.splits _
        rw [hspl.eq_prod_roots_of_monic (Matrix.charpoly_monic (x.val - 1))]
        have hlen : (x.val - 1).charpoly.roots.card = n := by
          rw [← hspl.natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
        have hrep : (x.val - 1).charpoly.roots.map (fun a => Polynomial.X - Polynomial.C a) =
            Multiset.replicate n Polynomial.X := by
          rw [Multiset.eq_replicate]
          refine ⟨by rw [Multiset.card_map, hlen], fun q hq => ?_⟩
          obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hq
          simp [hroot a (Polynomial.isRoot_of_mem_roots ha)]
        rw [hrep, Multiset.prod_replicate]
      have hch := Matrix.aeval_self_charpoly (x.val - 1)
      simpa [hchar] using hch
    have hK_norm_B0 : ∀ g ∈ B0, ∀ y ∈ K, g * y * g⁻¹ ∈ K := by
      have hB0_norm_KU : ∀ g ∈ B0, ∀ y ∈ N0 ⊔ U, g * y * g⁻¹ ∈ K := fun g hg y hy => by
        let normK : Subgroup (Matrix (Fin n) (Fin n) B)ˣ :=
          { carrier := {z | g * z * g⁻¹ ∈ K}
            one_mem' := by simp [K.one_mem]
            mul_mem' := fun {y1 y2} h1 h2 => by
              change g * (y1 * y2) * g⁻¹ ∈ K
              rw [show g * (y1 * y2) * g⁻¹ = (g * y1 * g⁻¹) * (g * y2 * g⁻¹) by group]
              exact K.mul_mem h1 h2
            inv_mem' := fun {y1} hy1 => by
              change g * y1⁻¹ * g⁻¹ ∈ K
              rw [show g * y1⁻¹ * g⁻¹ = (g * y1 * g⁻¹)⁻¹ by group]
              exact K.inv_mem hy1 }
        have hle : N0 ⊔ U ≤ normK := sup_le
          (fun z hz => le_zclosure _ (Subgroup.mem_sup_left ((radSub_normal_parabSub e).2 g (hB0_le hg) z hz)))
          (fun z hz => by
            change g * z * g⁻¹ ∈ K
            obtain ⟨lg, hlg, hlgv, _⟩ := blockMat_mem_G (hm.co b) hG.1 (hB0_le hg)
            let n1 : (Matrix (Fin n) (Fin n) B)ˣ := g * lg⁻¹
            have hn1 : n1 ∈ N0 := by
              refine ⟨G.mul_mem (hB0_le hg).1 (G.inv_mem hlg.1), fun i j hij => ?_⟩
              have hlgi : ∀ a c, e a < e c → lg.inv a c = 0 := by
                rw [show lg.inv = lg.val⁻¹ from (TcV.un_inv lg).symm]
                exact (high_iff e _).mp (((high_iff e _).mpr (fun a c h => hlg.2 a c h.ne)).inv lg.isUnit)
              change (g.val * lg.inv) i j = (1 : Matrix (Fin n) (Fin n) B) i j
              by_cases heq : e i = e j
              · have := congrArg (fun M : Matrix (Fin n) (Fin n) B => M i j)
                  (show blockMat e g.val * lg.inv = 1 by rw [← hlgv]; exact lg.val_inv)
                have hm_eq : (g.val * lg.inv) i j = (blockMat e g.val * lg.inv) i j := by
                  rw [Matrix.mul_apply, Matrix.mul_apply]
                  refine Finset.sum_congr rfl fun k _ => ?_
                  by_cases h1 : e i = e k
                  · simp [blockMat, h1]
                  · simp only [blockMat, Matrix.of_apply, h1, ↓reduceIte, zero_mul]
                    have hl0 : lg.inv k j = 0 := by
                      have hbl_inv : LiuWeyl.WG.block e lg.inv := by
                        rw [show lg.inv = lg.val⁻¹ from (TcV.un_inv lg).symm]
                        exact blk_inv hlg.2 lg.isUnit
                      exact hbl_inv k j (fun h => h1 (heq.trans h.symm))
                    simp [hl0]
                rw [hm_eq, this]
              · have hlt : e i < e j := lt_of_le_of_ne hij heq
                rw [Matrix.one_apply_ne (fun eq => hlt.ne (congrArg e eq))]
                exact (high_iff e _).mp (((high_iff e _).mpr (hB0_le hg).2).mul
                  ((high_iff e _).mpr hlgi)) i j hlt
            have hz1 : lg * z * lg⁻¹ ∈ U := hU_norm_L0.2 lg hlg z hz
            have hz1P : lg * z * lg⁻¹ ∈ P0 := ⟨(hU_L0 hz1).1, fun i j hij => (hU_L0 hz1).2 i j hij.ne⟩
            have hcommN0 : n1 * ((lg * z * lg⁻¹) * n1⁻¹ * (lg * z * lg⁻¹)⁻¹) ∈ N0 :=
              N0.mul_mem hn1 ((radSub_normal_parabSub e).2 _ hz1P _ (N0.inv_mem hn1))
            rw [show g * z * g⁻¹ = (n1 * ((lg * z * lg⁻¹) * n1⁻¹ * (lg * z * lg⁻¹)⁻¹)) * (lg * z * lg⁻¹) by
              dsimp [n1]; group]
            exact le_zclosure _ (Subgroup.mul_mem _ (Subgroup.mem_sup_left hcommN0)
              (Subgroup.mem_sup_right hz1)))
        exact hle hy
      intro g hg y hy f hf
      rw [← eval_conjVars g y f]
      exact hy (bind₁ (conjVars g) f) fun z hz => by
        rw [eval_conjVars]; exact hB0_norm_KU g hg z hz f hf
    let C := zclosure (K ⊔ B0)
    have hK_solv : Group.IsSolvable K := kolchin_solvable K hK_unip
    have hC_solv : Group.IsSolvable C := by
      apply zclosure_solvable_of_solvable
      obtain ⟨mB, hmB⟩ := hB0.2.2.2.1.solvable
      obtain ⟨mK, hmK⟩ := hK_solv.solvable
      have hK_sub_norm : ∀ x ∈ K ⊔ B0, (∀ k ∈ K, x * k * x⁻¹ ∈ K) ∧ (∀ k ∈ K, x⁻¹ * k * x ∈ K) := by
        let normK2 : Subgroup (Matrix (Fin n) (Fin n) B)ˣ :=
          { carrier := {x | (∀ k ∈ K, x * k * x⁻¹ ∈ K) ∧ (∀ k ∈ K, x⁻¹ * k * x ∈ K)}
            one_mem' := ⟨fun k hk => by simpa using hk, fun k hk => by simpa using hk⟩
            mul_mem' := fun {x1 x2} h1 h2 => ⟨fun k hk => by
                rw [show (x1 * x2) * k * (x1 * x2)⁻¹ = x1 * (x2 * k * x2⁻¹) * x1⁻¹ by group]
                exact h1.1 _ (h2.1 k hk),
              fun k hk => by
                rw [show (x1 * x2)⁻¹ * k * (x1 * x2) = x2⁻¹ * (x1⁻¹ * k * x1) * x2 by group]
                exact h2.2 _ (h1.2 k hk)⟩
            inv_mem' := fun {x} hx1 => ⟨hx1.2, hx1.1⟩ }
        have hle : K ⊔ B0 ≤ normK2 := sup_le
          (fun z hz => ⟨fun k hk => K.mul_mem (K.mul_mem hz hk) (K.inv_mem hz),
                        fun k hk => K.mul_mem (K.mul_mem (K.inv_mem hz) hk) hz⟩)
          (fun z hz => ⟨fun k hk => hK_norm_B0 z hz k hk,
                        fun k hk => by simpa using hK_norm_B0 z⁻¹ (B0.inv_mem hz) k hk⟩)
        exact fun x hx => hle hx
      have hder_KB : ∀ j : ℕ, ∀ x ∈ (Subgroup.derivedSeries ↥(K ⊔ B0) j).map (K ⊔ B0).subtype,
          ∃ k ∈ K, ∃ b' ∈ (Subgroup.derivedSeries ↥B0 j).map B0.subtype, x = k * b' := by
        intro j; induction j with
        | zero =>
          rintro _ ⟨x, _, rfl⟩
          have hmul : ∀ y ∈ K ⊔ B0, ∃ k ∈ K, ∃ b' ∈ B0, y = k * b' := by
            let prodKB : Subgroup (Matrix (Fin n) (Fin n) B)ˣ :=
              { carrier := {y | ∃ k ∈ K, ∃ b' ∈ B0, y = k * b'}
                one_mem' := ⟨1, K.one_mem, 1, B0.one_mem, (mul_one 1).symm⟩
                mul_mem' := by
                  rintro _ _ ⟨k1, hk1, b1, hb1, rfl⟩ ⟨k2, hk2, b2, hb2, rfl⟩
                  exact ⟨k1 * (b1 * k2 * b1⁻¹), K.mul_mem hk1 (hK_norm_B0 b1 hb1 k2 hk2),
                    b1 * b2, B0.mul_mem hb1 hb2, by group⟩
                inv_mem' := by
                  rintro _ ⟨k1, hk1, b1, hb1, rfl⟩
                  exact ⟨b1⁻¹ * k1⁻¹ * b1, by simpa using hK_norm_B0 b1⁻¹ (B0.inv_mem hb1) k1⁻¹ (K.inv_mem hk1),
                    b1⁻¹, B0.inv_mem hb1, by group⟩ }
            have hle : K ⊔ B0 ≤ prodKB := sup_le
              (fun z hz => ⟨z, hz, 1, B0.one_mem, (mul_one z).symm⟩)
              (fun z hz => ⟨1, K.one_mem, z, hz, (one_mul z).symm⟩)
            exact fun y hy => hle hy
          obtain ⟨k, hk, b', hb', he⟩ := hmul x.val x.property
          exact ⟨k, hk, b', ⟨⟨b', hb'⟩, trivial, rfl⟩, he⟩
        | succ j ih =>
          rintro _ ⟨x, hx, rfl⟩
          have hx' : x ∈ ⁅Subgroup.derivedSeries ↥(K ⊔ B0) j, Subgroup.derivedSeries ↥(K ⊔ B0) j⁆ := hx
          rw [Subgroup.commutator_def] at hx'
          let prodD : Subgroup ↥(K ⊔ B0) :=
            { carrier := {y | ∃ k ∈ K, ∃ b' ∈ (Subgroup.derivedSeries ↥B0 (j + 1)).map B0.subtype, y.val = k * b'}
              one_mem' := ⟨1, K.one_mem, 1, ⟨1, Subgroup.one_mem _, rfl⟩, (mul_one 1).symm⟩
              mul_mem' := by
                rintro _ _ ⟨k1, hk1, b1, hb1, he1⟩ ⟨k2, hk2, b2, hb2, he2⟩
                have hb1B : b1 ∈ B0 := by obtain ⟨b1', _, rfl⟩ := hb1; exact b1'.property
                exact ⟨k1 * (b1 * k2 * b1⁻¹), K.mul_mem hk1 (hK_norm_B0 b1 hb1B k2 hk2),
                  b1 * b2, Subgroup.mul_mem _ hb1 hb2, by change _ * _ = _; rw [he1, he2]; group⟩
              inv_mem' := by
                rintro _ ⟨k1, hk1, b1, hb1, he1⟩
                have hb1B : b1 ∈ B0 := by obtain ⟨b1', _, rfl⟩ := hb1; exact b1'.property
                exact ⟨b1⁻¹ * k1⁻¹ * b1, by simpa using hK_norm_B0 b1⁻¹ (B0.inv_mem hb1B) k1⁻¹ (K.inv_mem hk1),
                  b1⁻¹, Subgroup.inv_mem _ hb1, by change _⁻¹ = _; rw [he1]; group⟩ }
          have hle : Subgroup.closure {g | ∃ p ∈ Subgroup.derivedSeries ↥(K ⊔ B0) j,
              ∃ q ∈ Subgroup.derivedSeries ↥(K ⊔ B0) j, p * q * p⁻¹ * q⁻¹ = g} ≤ prodD := by
            rw [Subgroup.closure_le]
            rintro _ ⟨u, hu, v, hv, rfl⟩
            obtain ⟨k1, hk1, b1, ⟨⟨b1', hb1'⟩, hb1m, rfl⟩, he1⟩ := ih u.val ⟨u, hu, rfl⟩
            obtain ⟨k2, hk2, b2, ⟨⟨b2', hb2'⟩, hb2m, rfl⟩, he2⟩ := ih v.val ⟨v, hv, rfl⟩
            have hbc : b1' * b2' * b1'⁻¹ * b2'⁻¹ ∈ (Subgroup.derivedSeries ↥B0 (j + 1)).map B0.subtype := by
              let b1u : ↥B0 := ⟨b1', hb1'⟩
              let b2u : ↥B0 := ⟨b2', hb2'⟩
              refine ⟨b1u * b2u * b1u⁻¹ * b2u⁻¹, ?_, rfl⟩
              have hmem : b1u * b2u * b1u⁻¹ * b2u⁻¹ ∈ Subgroup.closure
                  {g | ∃ p ∈ Subgroup.derivedSeries ↥B0 j,
                    ∃ q ∈ Subgroup.derivedSeries ↥B0 j, p * q * p⁻¹ * q⁻¹ = g} :=
                Subgroup.subset_closure ⟨b1u, hb1m, b2u, hb2m, rfl⟩
              exact hmem
            refine ⟨k1 * (b1' * k2 * b1'⁻¹) * ((b1' * b2' * b1'⁻¹) * k1⁻¹ * (b1' * b2' * b1'⁻¹)⁻¹) *
                ((b1' * b2' * b1'⁻¹ * b2'⁻¹) * k2⁻¹ * (b1' * b2' * b1'⁻¹ * b2'⁻¹)⁻¹),
              ?_, b1' * b2' * b1'⁻¹ * b2'⁻¹, hbc, ?_⟩
            · have h1 := (hK_sub_norm b1' (Subgroup.mem_sup_right hb1')).1 k2 hk2
              have h2 := (hK_sub_norm (b1' * b2' * b1'⁻¹) (Subgroup.mem_sup_right (B0.mul_mem (B0.mul_mem hb1' hb2') (B0.inv_mem hb1')))).1 k1⁻¹ (K.inv_mem hk1)
              have h3 := (hK_sub_norm (b1' * b2' * b1'⁻¹ * b2'⁻¹) (Subgroup.mem_sup_right (B0.mul_mem (B0.mul_mem (B0.mul_mem hb1' hb2') (B0.inv_mem hb1')) (B0.inv_mem hb2')))).1 k2⁻¹ (K.inv_mem hk2)
              exact K.mul_mem (K.mul_mem (K.mul_mem hk1 h1) h2) h3
            · change u.val * v.val * u.val⁻¹ * v.val⁻¹ = _
              dsimp only [Subgroup.coe_subtype] at he1 he2
              rw [he1, he2]; group
          exact hle hx'
      have hle_K : (Subgroup.derivedSeries ↥(K ⊔ B0) mB).map (K ⊔ B0).subtype ≤ K := by
        intro x hx
        obtain ⟨k, hk, b', ⟨b0, hb0, rfl⟩, rfl⟩ := hder_KB mB x hx
        rw [hmB] at hb0
        have hb01 : b0 = 1 := hb0
        simpa [hb01] using hk
      have hstep : ∀ j : ℕ, (Subgroup.derivedSeries ↥(K ⊔ B0) (mB + j)).map (K ⊔ B0).subtype ≤
          (Subgroup.derivedSeries ↥K j).map K.subtype := by
        intro j; induction j with
        | zero =>
          intro x hx; simpa [Subgroup.derivedSeries_zero] using hle_K hx
        | succ j ih =>
          rw [show mB + (j + 1) = (mB + j) + 1 by omega]
          rintro _ ⟨x, hx, rfl⟩
          have hx' : x ∈ ⁅Subgroup.derivedSeries ↥(K ⊔ B0) (mB + j), Subgroup.derivedSeries ↥(K ⊔ B0) (mB + j)⁆ := hx
          rw [Subgroup.commutator_def] at hx'
          let targetK : Subgroup ↥(K ⊔ B0) :=
            { carrier := {y | y.val ∈ (Subgroup.derivedSeries ↥K (j + 1)).map K.subtype}
              one_mem' := Subgroup.one_mem ((Subgroup.derivedSeries ↥K (j + 1)).map K.subtype)
              mul_mem' := fun h1 h2 => Subgroup.mul_mem ((Subgroup.derivedSeries ↥K (j + 1)).map K.subtype) h1 h2
              inv_mem' := fun h1 => Subgroup.inv_mem ((Subgroup.derivedSeries ↥K (j + 1)).map K.subtype) h1 }
          have hle : Subgroup.closure {g | ∃ p ∈ Subgroup.derivedSeries ↥(K ⊔ B0) (mB + j),
              ∃ q ∈ Subgroup.derivedSeries ↥(K ⊔ B0) (mB + j), p * q * p⁻¹ * q⁻¹ = g} ≤ targetK := by
            rw [Subgroup.closure_le]
            rintro _ ⟨u, hu, v, hv, rfl⟩
            obtain ⟨uK, huK, huE⟩ := ih ⟨u, hu, rfl⟩
            obtain ⟨vK, hvK, hvE⟩ := ih ⟨v, hv, rfl⟩
            refine ⟨uK * vK * uK⁻¹ * vK⁻¹, ?_, by
              change uK.val * vK.val * uK.val⁻¹ * vK.val⁻¹ = u.val * v.val * u.val⁻¹ * v.val⁻¹
              dsimp only [Subgroup.coe_subtype] at huE hvE
              rw [huE, hvE]⟩
            change _ ∈ ⁅Subgroup.derivedSeries ↥K j, Subgroup.derivedSeries ↥K j⁆
            rw [Subgroup.commutator_def]
            exact Subgroup.subset_closure ⟨uK, huK, vK, hvK, rfl⟩
          exact hle hx'
      refine ⟨⟨mB + mK, ?_⟩⟩
      rw [eq_bot_iff]; intro x hx
      have hmem := hstep mK ⟨x, hx, rfl⟩
      rw [hmK] at hmem
      obtain ⟨k, hk, hke⟩ := hmem
      have hk1 : k = 1 := hk
      exact Subtype.ext (by change (K ⊔ B0).subtype x = 1; rw [← hke, hk1]; rfl)
    let C := zclosure (K ⊔ B0)
    have hC_B0 : C = B0 := hB0.2.2.2.2 C
      ((le_zclosure _).trans' (le_sup_right))
      (zclosure_le_of_closed (sup_le (hK_P0.trans fun _ hx => hx.1) hB0.1) hG.1)
      (zclosure_closed _)
      (zclosure_mul_irred hK_irred hB0.2.2.1 hK_norm_B0)
      hC_solv
    exact fun u hu => by
      rw [← hC_B0]
      exact mem_zclosure.mpr fun f hf => hf u (Subgroup.mem_sup_left (le_zclosure (N0 ⊔ U) (Subgroup.mem_sup_right hu)))
  -- Now conjugate by longest element of W(L0) to show U ≤ T.t.range, hence U = ⊥!
  obtain ⟨g0, t1, hg0_L0, htOf_g0, hall_neg⟩ :=
    exists_longest_levi hm hrefl h2 huniq hno2 b t0 ht0_reg
  have hU_le_B0' : U ≤ parabSub G (degree w (t1)) := by
    intro u hu
    have hconj_u : g0⁻¹ * u * g0 ∈ U :=
      hU_norm_L0.2 g0⁻¹ (L0.inv_mem hg0_L0) u hu
    have hB0_u : g0⁻¹ * u * g0 ∈ B0 := hU_le_B0 hconj_u
    refine ⟨(hU_L0 hu).1, ?_⟩
    have hdet0 : IsUnit g0.val.det := (Matrix.isUnit_iff_isUnit_det _).mp g0.isUnit
    have hAd' := WC.high_conj (z := g0.val⁻¹)
      (by
        have h1 : g0.val * g0.val⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet0
        exact isUnit_iff_exists_inv.mpr ⟨g0.val.det, by
          rw [mul_comm, ← Matrix.det_mul, h1, Matrix.det_one]⟩)
      (fun c => by
        rw [Matrix.nonsing_inv_nonsing_inv _ hdet0]
        have h1 := htOf_g0 c
        rw [← TcV.un_inv g0] at h1
        exact Eq.symm (by
          rw [← h1, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet0,
            Matrix.mul_one, Matrix.nonsing_inv_mul_cancel_left _ _ hdet0]))
      ((high_iff _ _).mpr hB0_u.2)
    rw [Matrix.nonsing_inv_nonsing_inv _ hdet0] at hAd'
    have heq_u : g0.val * (g0⁻¹ * u * g0).val * g0.val⁻¹ = u.val := by
      change g0.val * (g0.inv * u.val * g0.val) * g0.val⁻¹ = u.val
      rw [show g0.inv = g0.val⁻¹ from (TcV.un_inv g0).symm,
        Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet0, Matrix.mul_one,
        Matrix.mul_nonsing_inv_cancel_left _ _ hdet0]
    rw [heq_u] at hAd'
    exact (high_iff _ _).mp hAd'
  -- Apply FL.group_of_posStreams to H_TU := zclosure (T.t.range ⊔ U) and T.t.range!
  let H_TU := zclosure (T.t.range ⊔ U)
  have hU_norm_T : ∀ t ∈ T.t.range, ∀ u ∈ U, t * u * t⁻¹ ∈ U := fun t ht' u hu =>
    hU_norm_L0.2 t (by obtain ⟨s, rfl⟩ := ht'; refine ⟨T.inside ⟨s, rfl⟩, fun i j hij => by
      rw [ht s, TcV.T, Matrix.diagonal_apply_ne _ fun eq => hij (congrArg _ eq)]⟩) u hu
  have hH_TU_irred : ZIrreducible H_TU := by
    rw [show H_TU = zclosure (U ⊔ T.t.range) by rw [sup_comm]]
    exact zclosure_mul_irred hU_irred (torus_irred T) hU_norm_T
  have hT_le_B0 : T.t.range ≤ B0 := by
    rintro _ ⟨s, rfl⟩
    exact ⟨T.inside ⟨s, rfl⟩, fun i j hij => by
      rw [ht s, TcV.T, Matrix.diagonal_apply_ne _ fun eq => hij.ne (congrArg _ eq)]⟩
  have hT_le_B0' : T.t.range ≤ parabSub G (degree w (t1)) := by
    rintro _ ⟨s, rfl⟩
    exact ⟨T.inside ⟨s, rfl⟩, fun i j hij => by
      rw [ht s, TcV.T, Matrix.diagonal_apply_ne _ fun eq => hij.ne (congrArg _ eq)]⟩
  have hT_le_L0 : T.t.range ≤ L0 := by
    rintro _ ⟨s, rfl⟩
    exact ⟨T.inside ⟨s, rfl⟩, fun i j hij => by
      rw [ht s, TcV.T, Matrix.diagonal_apply_ne _ fun eq => hij (congrArg _ eq)]⟩
  have hH_TU_B0 : H_TU ≤ B0 := zclosure_le_of_closed (sup_le hT_le_B0 hU_le_B0) (parabSub_closed hG.1 _)
  have hH_TU_B0' : H_TU ≤ parabSub G (degree w (t1)) :=
    zclosure_le_of_closed (sup_le hT_le_B0' hU_le_B0') (parabSub_closed hG.1 _)
  have hH_TU_L0 : H_TU ≤ L0 := zclosure_le_of_closed (sup_le hT_le_L0 hU_L0) (leviSub_closed hG.1 _)
  have hH_TU_le_T : H_TU ≤ T.t.range := by
    let TH : TorusChart r H_TU :=
      { t := T.t, inside := (le_sup_left.trans (le_zclosure _)),
        injective := T.injective, regular := T.regular,
        inverse := T.inverse, maximal := fun g hg hc => T.maximal g (hH_TU_L0 hg).1 hc }
    apply FL.group_of_posStreams TH hH_TU_irred (zclosure_closed _)
      (le_sup_left.trans (le_zclosure _)) (torus_irred TH) (torus_closed_sub hG.1) le_rfl
    intro a ha ho
    exfalso
    obtain ⟨Y, hYH, hYn, hYw⟩ := ho
    have hYG : Y ∈ FL.tangent G := (PinLines.tangent_bridge G Y).mp fun f hf =>
      (PinLines.tangent_bridge H_TU Y).mpr hYH f fun x hx => hf x (hH_TU_L0 hx).1
    have hYwt : ∀ i j, Y i j ≠ 0 → w i - w j = a := (PinMatrix.weight_iff TH.t ht a Y).mpr hYw
    obtain ⟨i, j, hij⟩ : ∃ i j : Fin n, Y i j ≠ 0 := by
      by_contra! h; exact hYn (Matrix.ext h)
    have hne : i ≠ j := fun he => by subst he; exact ha (by rw [← hYwt i i hij, sub_self])
    have hpin : TcV.pin G w a Y := (PinLines.pin_iff ht).mpr ⟨hYn, hYG, hYw⟩
    have hlie : WG.lie (TcV.pts G) Y := RPar.Roots.pinLie hpin
    obtain ⟨c', hc'⟩ := RPar.Roots.witness hm hlie hne hij
    have heq_a : w i - w j = a := hYwt i j hij
    rw [heq_a] at hc'
    have hYb : TcV.pair a b = 0 := by
      have hbd : degree w b i = degree w b j := by
        by_contra hne_d
        have h0 := (PinLines.tangent_bridge H_TU Y).mpr hYH (X (true, i, j)) fun x hx => by
          simpa [Orbit4.point] using (hH_TU_L0 hx).2 i j hne_d
        exact hij (by simpa [Orbit4.jet, Orbit4.dir, Orbit4.base] using h0)
      rw [← heq_a, pair_sub_l]; exact sub_eq_zero.mpr hbd
    have hYt0 : 0 ≤ TcV.pair a t0 := by
      by_contra! hlt
      have hlt' : degree w t0 i < degree w t0 j := by
        rw [← heq_a, pair_sub_l] at hlt; simp [degree]; omega
      have h0 := (PinLines.tangent_bridge H_TU Y).mpr hYH (X (true, i, j)) fun x hx => by
        simpa [Orbit4.point] using (hH_TU_B0 hx).2 i j hlt'
      exact hij (by simpa [Orbit4.jet, Orbit4.dir, Orbit4.base] using h0)
    have hYt0' : 0 ≤ TcV.pair a (t1) := by
      by_contra! hlt
      have hlt' : degree w (t1) i < degree w (t1) j := by
        rw [← heq_a, pair_sub_l] at hlt; simp [degree]; omega
      have h0 := (PinLines.tangent_bridge H_TU Y).mpr hYH (X (true, i, j)) fun x hx => by
        simpa [Orbit4.point] using (hH_TU_B0' hx).2 i j hlt'
      exact hij (by simpa [Orbit4.jet, Orbit4.dir, Orbit4.base] using h0)
    rcases lt_or_gt_of_ne (ht0_reg (a, c') hc') with hneg | hpos
    · exact absurd hneg.le (not_le.mpr (lt_of_le_of_ne hYt0 (ht0_reg (a, c') hc').symm))
    · linarith [hall_neg (a, c') hc' hYb hpos]
  -- Every u ∈ U ≤ T.t.range is diagonal and unipotent, hence u = 1!
  intro x hxH
  have hπU : π ⟨x, hHP hxH⟩ ∈ U := le_zclosure U0 ⟨⟨x, hHP hxH⟩, hxH, rfl⟩
  have hπT : π ⟨x, hHP hxH⟩ ∈ T.t.range := hH_TU_le_T (le_zclosure _ (Subgroup.mem_sup_right hπU))
  obtain ⟨s, hs⟩ := hπT
  have hdiag : ∀ i j : Fin n, i ≠ j → (π ⟨x, hHP hxH⟩).val i j = 0 := fun i j hij => by
    rw [← hs, ht s, TcV.T, Matrix.diagonal_apply_ne _ hij]
  have h1diag : ∀ i : Fin n, (π ⟨x, hHP hxH⟩).val i i = 1 := fun i => by
    have hun := hU_unip _ hπU
    have hpow : ∀ k : ℕ, (((π ⟨x, hHP hxH⟩).val - 1) ^ k) i i =
        ((π ⟨x, hHP hxH⟩).val i i - 1) ^ k := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single i]
        · rw [ih, Matrix.sub_apply, Matrix.one_apply_eq, pow_succ]
        · intro j _ hji; rw [Matrix.sub_apply, hdiag j i hji, Matrix.one_apply_ne hji, sub_zero, mul_zero]
        · intro h; exact absurd (Finset.mem_univ i) h
    have h0 := congrArg (fun M : Matrix (Fin n) (Fin n) B => M i i) hun
    rw [hpow n, Matrix.zero_apply] at h0
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h0)
  refine ⟨(hHP hxH).1, fun i j hle => ?_⟩
  by_cases heq : e i = e j
  · have hb_eq : (π ⟨x, hHP hxH⟩).val i j = x.val i j := by
      simp [π, blockMat, heq]
    rw [← hb_eq]
    by_cases hij : i = j
    · subst hij; rw [h1diag i, Matrix.one_apply_eq]
    · rw [hdiag i j hij, Matrix.one_apply_ne hij]
  · have hlt : e i < e j := lt_of_le_of_ne hle heq
    rw [(hHP hxH).2 i j hlt, Matrix.one_apply_ne (fun eq => hlt.ne (congrArg e eq))]

end RadicalSpec

end
end IRPC
