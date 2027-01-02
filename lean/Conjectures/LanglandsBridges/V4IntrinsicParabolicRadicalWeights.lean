import Mathlib
import Conjectures.LanglandsBridges.V4InnerRationalParabolicCocharacters.StdClassify
import Conjectures.LanglandsBridges.V4SeparableTorusRootExtraction

/- The chart construction and connectedness conversion adapt the verified
   V4InnerRationalParabolicCocharacters.Descent and V4InnerRationalParabolicCocharacters
   of CGandGameEngineLearner/goldbach-proofs. Here separable density is derived
   from the vanishing ideal, and the radical is transported from a torus chart. -/

open MvPolynomial in
theorem intrinsicDense {F B : Type} [Field F] [Infinite F] [Field B] [Algebra F B]
    [IsAlgClosed B] [Algebra.IsAlgebraic F B] {n : ℕ}
    (p : ℕ) [Fact p.Prime] [CharP F p] (G : Subgroup (Matrix (Fin n) (Fin n) B)ˣ)
    (hcl : ∀ x : (Matrix (Fin n) (Fin n) B)ˣ, (∀ f, TcV.van G f → eval (TcV.pt x.val x.inv) f = 0) → x ∈ G)
    (hirr : ∀ f g, TcV.van G (f*g) → TcV.van G f ∨ TcV.van G g)
    (hsep : ∀ f, TcV.van G f → f ∈ Ideal.span {q | TcV.van G q ∧ ∀ i, IsSeparable F (q.coeff i)})
    (f : MvPolynomial (TcV.Z n) B) (hne : ∃ g ∈ G, eval (TcV.pt g.val g.inv) f ≠ 0) :
    ∃ g ∈ G, (∀ i j, IsSeparable F (g.val i j)) ∧ eval (TcV.pt g.val g.inv) f ≠ 0 := by
  classical
  let L := separableClosure F B
  let v := fun x : G => TcV.pt x.val.val x.val.inv
  have hv (q) : TcV.van G q ↔ ∀ y, eval (v y) q = 0 :=
    ⟨fun h y => h y.val y.property, fun h y hy => h ⟨y,hy⟩⟩
  have hrat : ∀ q, TcV.van G q → q ∈ Ideal.span {q | TcV.van G q ∧
      ∃ a : MvPolynomial (TcV.Z n) L, MvPolynomial.map (algebraMap L B) a = q} := by
    intro q hq
    refine Ideal.span_mono ?_ (hsep _ hq)
    rintro t ⟨ht,hs⟩
    refine ⟨ht, mem_range_map_iff_coeffs_subset.mpr ?_⟩
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_coeffs_iff.mp hz
    exact ⟨⟨_, hs i⟩, rfl⟩
  have hn : ¬ TcV.van G f := fun h => by
    obtain ⟨g,hg,hgn⟩ := hne
    exact hgn (h g hg)
  let : Infinite L := Infinite.of_injective _ (algebraMap F L).injective
  let : CharP L p := CharP.of_ringHom_of_ne_zero (algebraMap F L) p (Fact.out : p.Prime).ne_zero
  let : Algebra.IsIntegral L B := ⟨fun x => (Algebra.IsIntegral.isIntegral (R := F) x).tower_top⟩
  obtain ⟨a,hne',hvan,hs⟩ := SepReg.hitPoint (F := L) p v (TcV.van G) hv hirr hrat f hn
  have hsep' (i) : IsSeparable F (a i) :=
    IsSeparable.of_algebra_isSeparable_of_isSeparable F (hs i)
  let M := Matrix (Fin n) (Fin n) B
  let A : Bool → M := fun b i j => a (b,i,j)
  have inv (b : Bool) : A b * A (!b) = 1 := by
    ext i j
    let q : MvPolynomial (TcV.Z n) B :=
      (∑ k, X (b,i,k) * X (!b,k,j)) - C ((1 : M) i j)
    have hz : TcV.van G q := by
      intro y _
      have mul : (if b then y.val else y.inv) * (if !b then y.val else y.inv) = 1 := by
        cases b
        · exact y.inv_val
        · exact y.val_inv
      have h := congrArg (fun z : M => z i j) mul
      cases b <;> simpa [q,TcV.pt,Matrix.mul_apply,sub_eq_zero] using h
    rw [Matrix.mul_apply]
    simpa [q,A,sub_eq_zero] using hvan q hz
  let x : Mˣ := ⟨A true,A false,inv true,inv false⟩
  have hx : TcV.pt x.val x.inv = a := by
    funext i
    rcases i with ⟨_|_,i,j⟩ <;> rfl
  refine ⟨x,hcl x ?_,fun i j => hsep' (true,i,j),?_⟩
  · rw [hx]
    exact hvan
  · rwa [hx]

open NPGroupRoute.MaxWeights in
set_option maxHeartbeats 3400000 in
theorem intrinsicModel (p n : ℕ) [Fact p.Prime] (F : Type) [Field F]
    [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    (G : Subgroup (Matrix (Fin n) (Fin n) (AlgebraicClosure F))ˣ)
    (hcl : ∀ x : (Matrix (Fin n) (Fin n) (AlgebraicClosure F))ˣ,
      (∀ f, TcV.van G f → MvPolynomial.eval (TcV.pt x.val x.inv) f = 0) → x ∈ G)
    (hirr : ∀ f g, TcV.van G (f*g) → TcV.van G f ∨ TcV.van G g)
    (hsep : ∀ f, TcV.van G f → f ∈ Ideal.span {q | TcV.van G q ∧ ∀ i, IsSeparable F (q.coeff i)})
    (hred : ∀ N : Subgroup G, N.Normal → (∀ g∈N, (g.val.val-1)^n=0) → N=⊥) :
    ∃ (r : ℕ) (D : Finset (TcV.X r × TcV.X r)),
      (∀ d∈D,TcV.pair d.1 d.2=2) ∧
      (∀ d∈D,∀ e∈D,(d.1=e.1 ∨ d.2=e.2) → d=e) ∧
      (∀ d∈D,∀ e∈D,
        (e.1 - TcV.pair e.1 d.2 • d.1,e.2 - TcV.pair d.1 e.2 • d.2)∈D) ∧
      (∀ d∈D,∀ e∈D,e.1 ≠ (2:ℤ) • d.1 ∧ e.2 ≠ (2:ℤ) • d.2) ∧
      ∃ (c : (Matrix (Fin n) (Fin n) (AlgebraicClosure F))ˣ) (w : Fin n → TcV.X r),
        RPar.sep F c.val ∧ RPar.sep F c.inv ∧
        RPar.Roots.Shape (G.map (MulAut.conj c).toMonoidHom) w D := by
  classical
  have : Infinite (RatFunc (ZMod p)) := Infinite.of_injective _ (RatFunc.algebraMap_injective (ZMod p))
  have : Infinite F := Infinite.of_injective _ (algebraMap (RatFunc (ZMod p)) F).injective
  have : CharP F p := CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F)
    p (Fact.out : p.Prime).ne_zero
  obtain ⟨b,w,hw,hm⟩ := exists_maximal (SatakeData.group G)
  obtain ⟨hi,hc,hr⟩ := TorBasis.transport hcl hirr hred b
  have e := TorBasis.frame_eq G b
  have huw := hw
  have hum := hm
  rw [← e] at huw hum
  obtain ⟨q,hq,ho⟩ := TorBasis.reg_open p b e (TorBasis.into_irred hi)
    (TorBasis.into_closed hc) hr huw hum
  have hn : ∃ g ∈ G, MvPolynomial.eval (TcV.pt g.val g.inv) q ≠ 0 := by
    by_contra! h
    exact hq h
  obtain ⟨x,hx,hs,hnz⟩ := intrinsicDense (F := F) p G hcl hirr hsep q hn
  have hrx := ho x hx hnz
  rw [e] at hrx
  have hs' : RPar.sep F x.val := fun i j => hs i j
  obtain ⟨c,hcs,hwc,hmc⟩ := TorDiag.find_sep p (SatakeData.group G) b hw hm hs' hrx
  obtain ⟨r,u,D,⟨ha,hb,hc',hd⟩,hmod⟩ := TorBasis.ready p hcl hirr hred c hwc hmc
  refine ⟨r,D,ha,hb,hc',hd,c⁻¹,u,hcs,?_,hmod⟩
  change RPar.sep F (c⁻¹).inv
  rw [← TcV.un_inv c⁻¹]
  exact hcs.inv (c⁻¹).isUnit

open MvPolynomial in
theorem intrinsicRegular {r : ℕ} (D : Finset (TcV.X r × TcV.X r))
    (h2 : ∀ d∈D, TcV.pair d.1 d.2 = 2) :
    ∃ h : TcV.X r, ∀ d∈D, TcV.pair d.1 h ≠ 0 := by
  classical
  let lin : TcV.X r → MvPolynomial (Fin r) ℤ := fun a =>
    ∑ i : Fin r, C (a i) * X i
  have hev (a x : TcV.X r) : eval x (lin a) = TcV.pair a x := by
    simp [lin, TcV.pair]
  have hn : (∏ d ∈ D, lin d.1) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr ?_
    intro d hd hz
    have he := hev d.1 d.2
    rw [hz,map_zero,h2 d hd] at he
    norm_num at he
  by_contra! h
  apply hn
  apply MvPolynomial.funext
  intro x
  obtain ⟨d, hd, hx⟩ := h x
  rw [map_prod, map_zero]
  exact Finset.prod_eq_zero hd ((hev d.1 x).trans hx)

theorem intrinsicPowers {B : Type} [Field B] {n : ℕ}
    {G H : Subgroup (Matrix (Fin n) (Fin n) B)ˣ} {e : Fin n → ℤ}
    (a : (Matrix (Fin n) (Fin n) B)ˣ)
    (hH : H = G.map (MulAut.conj a⁻¹).toMonoidHom)
    (hw : LiuWeyl.WY.co (TcV.pts H) e) :
    ∀ t : Bˣ, ∃ x∈G, x.val = a.val * Matrix.diagonal (fun i => t.val ^ e i) * a.inv := by
  intro t
  obtain ⟨y, hy, ey⟩ := hw t
  rw [hH] at hy
  obtain ⟨x, hx, ex⟩ := hy
  change a⁻¹ * x * (a⁻¹)⁻¹ = y at ex
  have hxy : x = a * y * a⁻¹ := by rw [← ex]; group
  refine ⟨x,hx,?_⟩
  rw [hxy, Units.val_mul, Units.val_mul, ey]
  simp only [LiuWeyl.WY.pt,Units.val_zpow_eq_zpow_val]
  rfl



namespace IRPC
noncomputable section
open MvPolynomial Matrix Filter IntermediateField
open ResearchSupport.Defs.Ramanujan.C3
open FL PinLines RPar RPar.Roots LiuWeyl

section SepDensity
variable {F B : Type} [Field F] [Field B] [Algebra F B] {n : ℕ}

lemma dense_conj {G : Subgroup (Matrix (Fin n) (Fin n) B)ˣ}
    {a : (Matrix (Fin n) (Fin n) B)ˣ} (ha : RPar.sep F a.val)
    (hdense : ∀ f : MvPolynomial (TcV.Z n) B,
      (∃ g ∈ G, eval (TcV.pt g.val g.inv) f ≠ 0) →
      ∃ g ∈ G, (∀ i j, IsSeparable F (g.val i j)) ∧ eval (TcV.pt g.val g.inv) f ≠ 0) :
    let G' := G.map (MulAut.conj a).toMonoidHom
    ∀ f : MvPolynomial (TcV.Z n) B, (∃ g ∈ G', eval (TcV.pt g.val g.inv) f ≠ 0) →
      ∃ g ∈ G', (∀ i j, IsSeparable F (g.val i j)) ∧ eval (TcV.pt g.val g.inv) f ≠ 0 := by
  intro G' f hf
  obtain ⟨_, ⟨g, hg, rfl⟩, hne⟩ := hf
  obtain ⟨x, hx, hsep, hfx⟩ := hdense (bind₁ (conjVars a) f)
    ⟨g, hg, by rw [eval_conjVars]; exact hne⟩
  have hs : RPar.sep F x.val := fun i j => mem_separableClosure_iff.mpr (hsep i j)
  have hi : RPar.sep F a.inv := by
    rw [← TcV.un_inv a]
    exact ha.inv a.isUnit
  have ht : RPar.sep F (a * x * a⁻¹).val := (ha.mul hs).mul hi
  rw [eval_conjVars] at hfx
  exact ⟨a * x * a⁻¹, ⟨x, hx, rfl⟩, fun i j => mem_separableClosure_iff.mp (ht i j), hfx⟩

end SepDensity

section SepChartGeneral
variable {p n r : ℕ} [Fact p.Prime] {F B : Type} [Field F] [CharP F p]
variable [Field B] [Algebra F B] [Normal F B] [IsAlgClosed B] [CharP B p]
variable {w : Fin n → TcV.X r} {D : Finset (TcV.X r × TcV.X r)} {h : TcV.X r}
variable {G : Subgroup (Matrix (Fin n) (Fin n) B)ˣ}
variable {σ : (B ≃ₐ[F] B) →* Equiv.Perm (Fin n)}

/- Adapted from IRPC.find_sep_chart in the verified
   Conjectures.LanglandsBridges.V4InnerRationalParabolicCocharacters.Descent.
   Density of separable points replaces the integral presentation. -/
set_option maxHeartbeats 2000000 in
lemma find_sep_chart_of_co (p : ℕ) [Fact p.Prime] [CharP F p] [CharP B p] [Infinite F]
    (hdense : ∀ f : MvPolynomial (TcV.Z n) B,
      (∃ g ∈ G, eval (TcV.pt g.val g.inv) f ≠ 0) →
      ∃ g ∈ G, (∀ i j, IsSeparable F (g.val i j)) ∧ eval (TcV.pt g.val g.inv) f ≠ 0)
    (hcG : WG.closed (TcV.pts G)) (e : Fin n → ℤ) (hco : WY.co (TcV.pts G) e)
    {Q N : Subgroup (Matrix (Fin n) (Fin n) B)ˣ} (hQG : Q ≤ G)
    (hsepQ : ∀ f : MvPolynomial (TcV.Z n) B,
      (∀ g ∈ Q, eval (TcV.pt g.val g.inv) f = 0) →
      f ∈ Ideal.span {q : MvPolynomial (TcV.Z n) B |
        (∀ g ∈ Q, eval (TcV.pt g.val g.inv) q = 0) ∧
        ∀ s, IsSeparable F (q.coeff s)})
    {g0 : (Matrix (Fin n) (Fin n) B)ˣ} (hg0 : g0 ∈ G)
    (hQ0 : ∀ x ∈ G, x ∈ Q ↔ g0⁻¹ * x * g0 ∈ parabSub G e)
    (hN0 : ∀ x ∈ G, x ∈ N ↔ g0⁻¹ * x * g0 ∈ radSub G e) :
    ∃ a0 : (Matrix (Fin n) (Fin n) B)ˣ, a0 ∈ G ∧ RPar.sep F a0.val ∧
      (∀ x ∈ G, x ∈ Q ↔ a0⁻¹ * x * a0 ∈ parabSub G e) ∧
      (∀ x ∈ G, x ∈ N ↔ a0⁻¹ * x * a0 ∈ radSub G e) := by
  classical
  have ev_bind₁ {σ τ R : Type} [CommSemiring R] (a : τ → R)
      (f : σ → MvPolynomial τ R) (q : MvPolynomial σ R) :
      eval a (bind₁ f q) = eval (fun i => eval a (f i)) q := by
    induction q using MvPolynomial.induction_on with
    | C c => simp
    | add u v hu hv => simp [map_add, hu, hv]
    | mul_X u i hu => simp [map_mul, hu]
  -- Build polynomial f(x) = minor e (g0.inv * x) on Z n
  let leftMul : TcV.Z n → MvPolynomial (TcV.Z n) B := fun z =>
    match z with
    | (true, i, j) => ∑ k : Fin n, C (g0.inv i k) * X (true, k, j)
    | (false, i, j) => X (false, i, j)
  let f : MvPolynomial (TcV.Z n) B := bind₁ leftMul (TcV.up (WN.cellPoly e (1 : Matrix (Fin n) (Fin n) B)))
  have hfev (x : (Matrix (Fin n) (Fin n) B)ˣ) :
      eval (TcV.pt x.val x.inv) f = WN.minor e (g0.inv * x.val) := by
    rw [ev_bind₁]
    have hcomp : eval (fun z => eval (TcV.pt x.val x.inv) (leftMul z))
        (TcV.up (WN.cellPoly e 1)) =
        eval (WG.coords (g0.inv * x.val)) (WN.cellPoly e 1) := by
      have : ∀ q : WG.P B n,
          eval (fun z => eval (TcV.pt x.val x.inv) (leftMul z)) (TcV.up q) =
          eval (WG.coords (g0.inv * x.val)) q := by
        intro q
        induction q using MvPolynomial.induction_on with
        | C c => simp [TcV.up]
        | add u v hu hv => simp only [map_add, hu, hv]
        | mul_X u ij hu =>
          rcases ij with ⟨i, j⟩
          rw [map_mul, map_mul, map_mul, hu, show TcV.up (X (i, j)) = X (true, i, j) by simp [TcV.up],
            eval_X, eval_X]
          simp [leftMul, TcV.pt, WG.coords, Matrix.mul_apply]
      exact this _
    rw [hcomp, WN.cellPoly_eval, one_mul]; rfl
  have hne : ∃ x ∈ G, eval (TcV.pt x.val x.inv) f ≠ 0 := by
    refine ⟨g0, hg0, ?_⟩
    rw [hfev, g0.inv_val, WN.minor_one]
    exact one_ne_zero
  obtain ⟨wc, hwcG, hwcSep, hwcNe⟩ := hdense f hne
  rw [hfev] at hwcNe
  have hopen : WN.OpenCell e (g0.inv * wc.val) := WN.minor_ne.mp hwcNe
  have hgwG : g0.inv * wc.val ∈ TcV.pts G :=
    ⟨g0⁻¹ * wc, G.mul_mem (G.inv_mem hg0) hwcG, rfl⟩
  have hgwU : IsUnit (g0.inv * wc.val) := (g0⁻¹ * wc).isUnit
  obtain ⟨q, u, hqH, huL, hqu, hquU, huU, hqP, huP⟩ :=
    WN.big_cell (TcV.gd G) hco (g0.inv * wc.val)
      (WG.rational_point hgwG) hgwU hopen
  obtain ⟨gq, hgq, hgqv⟩ := hcG q hquU hqP
  obtain ⟨gu, hgu, hguv⟩ := hcG u huU huP
  -- g0⁻¹ * wc = gq⁻¹ * gu, so wc⁻¹ * g0 = gu⁻¹ * gq
  let uM : (Matrix (Fin n) (Fin n) B)ˣ := gu⁻¹
  have huMG : uM ∈ G := G.inv_mem hgu
  have huML : WN.Lower e uM.val := by
    rw [show uM.val = gu.val⁻¹ from (TcV.un_inv gu).symm]
    exact (hguv ▸ huL).inv
  have hqMG : gq ∈ parabSub G e := ⟨hgq, (high_iff e _).mp (hgqv ▸ hqH)⟩
  have hrel : wc⁻¹ * g0 = uM * gq := Units.ext (by
    change wc.inv * g0.val = gu.inv * gq.val
    rw [show wc.inv = wc.val⁻¹ from (TcV.un_inv wc).symm,
        show gu.inv = gu.val⁻¹ from (TcV.un_inv gu).symm]
    have heq : gq.val * (g0.inv * wc.val) = gu.val := by rwa [hgqv, hguv]
    have heq2 : (g0.inv * wc.val) * (wc.val⁻¹ * g0.val) = 1 := by
      rw [Matrix.mul_assoc,
        show wc.val * (wc.val⁻¹ * g0.val) = (wc.val * wc.val⁻¹) * g0.val by rw [Matrix.mul_assoc],
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp wc.isUnit),
        Matrix.one_mul,
        show g0.inv = g0.val⁻¹ from (TcV.un_inv g0).symm,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp g0.isUnit)]
    have hmul := congrArg (gu.val⁻¹ * ·) (show gq.val = gu.val * (wc.val⁻¹ * g0.val) by
      rw [← heq, Matrix.mul_assoc, heq2, Matrix.mul_one])
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).mp gu.isUnit), Matrix.one_mul] at hmul
    exact hmul.symm)
  -- Q' := wc⁻¹ * Q * wc = uM * parabSub G e * uM⁻¹
  let Q' := Q.map (MulAut.conj wc⁻¹).toMonoidHom
  have hQ'_eq : ∀ x ∈ G, x ∈ Q' ↔ uM⁻¹ * x * uM ∈ parabSub G e := by
    intro x hxG
    constructor
    · rintro ⟨y, hyQ, rfl⟩
      have hyG : y ∈ G := by
        have : y = wc * (wc⁻¹ * y * wc) * wc⁻¹ := by group
        rw [this]; exact G.mul_mem (G.mul_mem hwcG hxG) (G.inv_mem hwcG)
      have := (hQ0 y hyG).mp hyQ
      have hconj : uM⁻¹ * (wc⁻¹ * y * wc) * uM = gq * (g0⁻¹ * y * g0) * gq⁻¹ := by
        have h1 : wc * uM = g0 * gq⁻¹ := by
          have := congrArg (wc * ·) hrel
          rw [mul_inv_cancel_left] at this
          have := congrArg (· * gq⁻¹) this
          simpa [mul_assoc] using this.symm
        have h2 : uM⁻¹ * wc⁻¹ = gq * g0⁻¹ := by
          simpa [show (wc * uM)⁻¹ = uM⁻¹ * wc⁻¹ by group, show (g0 * gq⁻¹)⁻¹ = gq * g0⁻¹ by group] using congrArg Inv.inv h1
        calc uM⁻¹ * (wc⁻¹ * y * wc) * uM
          = (uM⁻¹ * wc⁻¹) * y * (wc * uM) := by group
          _ = (gq * g0⁻¹) * y * (g0 * gq⁻¹) := by rw [h2, h1]
          _ = gq * (g0⁻¹ * y * g0) * gq⁻¹ := by group
      change uM⁻¹ * (wc⁻¹ * y * wc) * uM ∈ parabSub G e
      rw [hconj]
      exact (parabSub G e).mul_mem ((parabSub G e).mul_mem hqMG this)
        ((parabSub G e).inv_mem hqMG)
    · intro hxP
      have h1 : wc * uM = g0 * gq⁻¹ := by
        have := congrArg (wc * ·) hrel
        rw [mul_inv_cancel_left] at this
        have := congrArg (· * gq⁻¹) this
        simpa [mul_assoc] using this.symm
      have h2 : uM⁻¹ * wc⁻¹ = gq * g0⁻¹ := by
        simpa [show (wc * uM)⁻¹ = uM⁻¹ * wc⁻¹ by group, show (g0 * gq⁻¹)⁻¹ = gq * g0⁻¹ by group] using congrArg Inv.inv h1
      refine ⟨wc * x * wc⁻¹, ?_, by change wc⁻¹ * (wc * x * wc⁻¹) * (wc⁻¹)⁻¹ = x; group⟩
      apply (hQ0 _ (G.mul_mem (G.mul_mem hwcG hxG) (G.inv_mem hwcG))).mpr
      have heq : g0⁻¹ * (wc * x * wc⁻¹) * g0 = gq⁻¹ * (uM⁻¹ * x * uM) * gq := by
        calc g0⁻¹ * (wc * x * wc⁻¹) * g0
          = gq⁻¹ * (gq * g0⁻¹) * (wc * x * wc⁻¹) * (g0 * gq⁻¹) * gq := by group
          _ = gq⁻¹ * (uM⁻¹ * wc⁻¹) * (wc * x * wc⁻¹) * (wc * uM) * gq := by rw [← h2, ← h1]
          _ = gq⁻¹ * (uM⁻¹ * x * uM) * gq := by group
      rw [heq]
      exact (parabSub G e).mul_mem ((parabSub G e).mul_mem ((parabSub G e).inv_mem hqMG) hxP) hqMG
  have hwcS : RPar.sep F wc.val := fun i j => mem_separableClosure_iff.mpr (hwcSep i j)
  have hsepQ' : ∀ f : MvPolynomial (TcV.Z n) B,
      (∀ g ∈ Q', eval (TcV.pt g.val g.inv) f = 0) →
      f ∈ Ideal.span {q : MvPolynomial (TcV.Z n) B |
        (∀ g ∈ Q', eval (TcV.pt g.val g.inv) q = 0) ∧
        ∀ s, IsSeparable F (q.coeff s)} :=
    sep_ideal_conj (by change RPar.sep F wc.inv; rw [← TcV.un_inv wc]; exact hwcS.inv wc.isUnit) hsepQ
  -- Prove uM is separable via Fs-derivation!
  have huMSep : RPar.sep F uM.val := by
    by_contra hns
    have hns' : ∃ x ∈ Finset.univ.image (fun ij : Fin n × Fin n => uM.val ij.1 ij.2),
        ¬ IsSeparable F x := by
      unfold RPar.sep at hns
      push Not at hns
      obtain ⟨i, j, hij⟩ := hns
      exact ⟨uM.val i j, Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩,
        fun hs => hij (mem_separableClosure_iff.mpr hs)⟩
    obtain ⟨K, D, hFsK, hmemK, hDs, hDmul, x0, hx0s, hx0K, hDx0⟩ :=
      exists_nonzero_sep_deriv (p := p) _ hns'
    have hD1 : D 1 = 0 := hDs 1 (mem_separableClosure_iff.mp (one_mem _))
    have huMK_mem : ∀ i j, uM.val i j ∈ K := fun i j =>
      hmemK _ (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)
    obtain ⟨uK, huK_eq⟩ := mat_unit_lift huMK_mem
    let Du : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => D (uK.val i j)
    let Xmat : Matrix (Fin n) (Fin n) K := uK.inv * Du
    have hXlo : ∀ i j, e j ≤ e i → Xmat i j = 0 := by
      have hDu_lo : ∀ i j, e j ≤ e i → Du i j = 0 := by
        intro i j hle
        have hval : (uK.val i j).val = (1 : Matrix (Fin n) (Fin n) B) i j := by
          have := congrArg (fun M : Matrix (Fin n) (Fin n) B => M i j)
            (congrArg Units.val huK_eq)
          simpa [huML i j hle] using this
        apply hDs
        rw [hval, Matrix.one_apply]
        split_ifs
        · exact mem_separableClosure_iff.mp (one_mem _)
        · exact mem_separableClosure_iff.mp (zero_mem _)
      intro i j hle
      change ∑ k : Fin n, uK.inv i k * Du k j = 0
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases h1 : e j ≤ e k
      · rw [hDu_lo k j h1, mul_zero]
      · have hki : e k ≤ e i := by omega
        have huk : uK.inv i k = (1 : Matrix (Fin n) (Fin n) K) i k := by
          apply K.val.injective
          have := huML.inv
          have hinv_eq : uM.inv = uM.val⁻¹ := (TcV.un_inv uM).symm
          have hval : (uK.inv i k).val = uM.inv i k := by
            have := congrArg Units.inv huK_eq
            exact congrArg (fun M : Matrix (Fin n) (Fin n) B => M i k) this
          exact hval.trans (by rw [hinv_eq, this i k hki]; simp [Matrix.one_apply])
        rw [huk, Matrix.one_apply]
        split_ifs with hik
        · subst hik; exact absurd hki (by omega)
        · exact zero_mul _
    have hX0 : Xmat = 0 := by
      ext i j
      by_cases hle : e j ≤ e i
      · exact congrArg Subtype.val (hXlo i j hle)
      · have hlt : e i < e j := by omega
        have hpow_ne : ∃ t : Fˣ, (algebraMap F B t.val) ^ (e j - e i).toNat ≠ 1 := by
          let P : Polynomial F := Polynomial.X ^ (e j - e i).toNat - 1
          have hP0 : P ≠ 0 := by
            intro h
            have hdeg := congrArg Polynomial.natDegree h
            simp only [P, Polynomial.natDegree_zero] at hdeg
            have hd := Polynomial.natDegree_X_pow_sub_C (n := (e j - e i).toNat) (1 : F)
            have : (e j - e i).toNat = 0 := by
              rw [show (1 : Polynomial F) = Polynomial.C 1 by simp] at hdeg
              omega
            omega
          have hinf : (Set.univ \ ({0} : Set F)).Infinite :=
            Set.infinite_univ.sdiff (Set.finite_singleton 0)
          obtain ⟨u, hu0, huP⟩ : ∃ u : F, u ≠ 0 ∧ P.eval u ≠ 0 := by
            by_contra! hall
            have : ∀ u ∈ Set.univ \ ({0} : Set F), P.IsRoot u := fun u hu => hall u hu.2
            exact hP0 (P.eq_zero_of_infinite_isRoot (hinf.mono this))
          refine ⟨Units.mk0 u hu0, fun he => huP ((algebraMap F B).injective (by
            have h1 : algebraMap F B (P.eval u) = 0 := by
              simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
                Polynomial.eval_one, map_sub, map_pow, map_one, Units.val_mk0] at he ⊢
              rw [he, sub_self]
            rwa [map_zero]))⟩
        obtain ⟨t, htne⟩ := hpow_ne
        let tB : Bˣ := Units.map (algebraMap F B).toMonoidHom t
        have htK : tB.val ∈ K := hFsK ((separableClosure F B).algebraMap_mem t.val)
        have hdiag_mem : ∀ a b, WY.pt e tB a b ∈ K := by
          intro a b
          simp only [WY.pt, Matrix.diagonal_apply]
          split_ifs
          · rw [Units.val_zpow_eq_zpow_val]
            cases e a with
            | ofNat k => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact pow_mem htK k
            | negSucc k => rw [zpow_negSucc]; exact inv_mem (pow_mem htK (k + 1))
          · exact zero_mem _
        obtain ⟨ptB, hptG, hptv⟩ := hco tB
        have hptP : ptB ∈ parabSub G e := ⟨hptG, fun a b hab => by
          rw [hptv, WY.pt, Matrix.diagonal_apply_ne _ (fun eq => hab.ne (congrArg e eq))]⟩
        obtain ⟨ptK, hptK_eq⟩ := mat_unit_lift (u := ptB) (fun a b => hptv ▸ hdiag_mem a b)
        let qK : (Matrix (Fin n) (Fin n) K)ˣ := uK * ptK * uK⁻¹
        have hqQ' : Units.map K.val.mapMatrix.toMonoidHom qK ∈ Q' := by
          have hqeq : Units.map K.val.mapMatrix.toMonoidHom qK = uM * ptB * uM⁻¹ := by
            simp only [qK, map_mul, map_inv, huK_eq, hptK_eq]
          rw [hqeq]
          apply (hQ'_eq _ (G.mul_mem (G.mul_mem huMG hptG) (G.inv_mem huMG))).mpr
          simpa [mul_assoc] using hptP
        let f0 : MvPolynomial (TcV.Z n) B :=
          ∑ a : Fin n, ∑ b : Fin n, C (uM.inv i a * uM.val b j) * X (true, a, b)
        have hf0_van : ∀ y ∈ Q', eval (TcV.pt y.val y.inv) f0 = 0 := by
          intro y hy
          have hyG : y ∈ G := by
            obtain ⟨z, hz, rfl⟩ := hy
            exact G.mul_mem (G.mul_mem (G.inv_mem hwcG) (hQG hz)) hwcG
          have hyP := (hQ'_eq y hyG).mp hy
          have := hyP.2 i j hlt
          have hsum : eval (TcV.pt y.val y.inv) f0 = (uM.inv * y.val * uM.val) i j := by
            simp only [f0, map_sum, map_mul, eval_C, eval_X, TcV.pt, ↓reduceIte,
              Matrix.mul_apply]
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
          rw [hsum]; exact this
        have hder0 := eval_deriv_ideal_zero hFsK D hDmul hDs hsepQ' qK hqQ' f0 hf0_van
        have hDpt_zero : (Matrix.of fun a b => D (ptK.val a b)) = 0 := by
          ext a b
          have hval : (ptK.val a b).val = WY.pt e tB a b := by
            have := congrArg (fun M : Matrix (Fin n) (Fin n) B => M a b)
              (congrArg Units.val hptK_eq)
            exact this.trans (congrArg (fun M : Matrix (Fin n) (Fin n) B => M a b) hptv)
          exact congrArg Subtype.val (hDs (ptK.val a b) (by
            rw [hval]
            have htB_s : tB.val ∈ separableClosure F B := (separableClosure F B).algebraMap_mem t.val
            exact mem_separableClosure_iff.mp (diag_sep htB_s e a b)))
        have hDq : (Matrix.of fun a b => D (qK.val a b)) =
            uK.val * (Xmat * ptK.val - ptK.val * Xmat) * uK.inv := by
          change (Matrix.of fun a b => D ((uK.val * ptK.val * uK.inv) a b)) = _
          rw [mat_deriv_mul D hDmul (uK.val * ptK.val) uK.inv,
              mat_deriv_mul D hDmul uK.val ptK.val,
              hDpt_zero, mat_deriv_inv D hDmul hD1 uK]
          simp only [Matrix.mul_zero, add_zero, Matrix.mul_neg, Xmat, Du]
          rw [mul_sub, sub_mul]
          simp only [Matrix.mul_assoc, sub_eq_add_neg]
          rw [← Matrix.mul_assoc uK.val uK.inv, uK.val_inv, Matrix.one_mul, add_comm]
        have hcoeff1 : (eval₂ Polynomial.C
            (fun z => Polynomial.C (TcV.pt qK.val qK.inv z).val +
              Polynomial.X * Polynomial.C (D (TcV.pt qK.val qK.inv z)).val) f0).coeff 1 =
            ((Xmat * ptK.val - ptK.val * Xmat) i j).val := by
          let dpt : TcV.Z n → Polynomial B := fun z =>
            Polynomial.C (TcV.pt qK.val qK.inv z).val +
              Polynomial.X * Polynomial.C (D (TcV.pt qK.val qK.inv z)).val
          have hcsum {ι : Type} (s : Finset ι) (g : ι → Polynomial B) :
              (∑ x ∈ s, g x).coeff 1 = ∑ x ∈ s, (g x).coeff 1 := map_sum (Polynomial.lcoeff B 1) g s
          have hlhs : (eval₂ Polynomial.C dpt f0).coeff 1 =
              ∑ a : Fin n, ∑ b : Fin n, (uM.inv i a * uM.val b j) * (D (qK.val a b)).val := by
            change (eval₂Hom Polynomial.C dpt f0).coeff 1 = _
            dsimp only [f0]
            simp only [map_sum, map_mul, eval₂Hom_C, eval₂Hom_X', hcsum]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            simp only [dpt, TcV.pt, ↓reduceIte, mul_add, Polynomial.coeff_add]
            rw [show Polynomial.C (uM.inv i a) * Polynomial.C (uM.val b j) *
                Polynomial.C (qK.val a b).val =
                Polynomial.C (uM.inv i a * uM.val b j * (qK.val a b).val) by rw [← map_mul, ← map_mul],
              Polynomial.coeff_C_succ, zero_add,
              show Polynomial.C (uM.inv i a) * Polynomial.C (uM.val b j) *
                (Polynomial.X * Polynomial.C (D (qK.val a b)).val) =
                Polynomial.X * Polynomial.C (uM.inv i a * uM.val b j * (D (qK.val a b)).val) by
                rw [map_mul, map_mul]; ring,
              Polynomial.coeff_X_mul, Polynomial.coeff_C_zero]
          rw [hlhs]
          have hval : ((uK.inv * (Matrix.of fun a b => D (qK.val a b)) * uK.val) i j).val =
              ∑ a : Fin n, ∑ b : Fin n,
                (uM.inv i a * uM.val b j) * (D (qK.val a b)).val := by
            change K.val (∑ b : Fin n, (∑ a : Fin n, uK.inv i a * D (qK.val a b)) * uK.val b j) = _
            rw [map_sum]; simp_rw [Finset.sum_mul, map_sum, map_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            have ha : (uK.inv i a).val = uM.inv i a := congrArg (fun M : Matrix (Fin n) (Fin n) B => M i a) (congrArg Units.inv huK_eq)
            have hb : (uK.val b j).val = uM.val b j := congrArg (fun M : Matrix (Fin n) (Fin n) B => M b j) (congrArg Units.val huK_eq)
            change (uK.inv i a).val * (D (qK.val a b)).val * (uK.val b j).val = _
            rw [ha, hb]; ring
          rw [← hval, hDq]
          have hcanc : uK.inv * (uK.val * (Xmat * ptK.val - ptK.val * Xmat) * uK.inv) * uK.val =
              Xmat * ptK.val - ptK.val * Xmat := by
            simp only [Matrix.mul_assoc, uK.inv_val, Matrix.mul_one, Matrix.one_mul]
            rw [← Matrix.mul_assoc uK.inv uK.val, uK.inv_val, Matrix.one_mul]
          rw [hcanc]
        change (eval₂ Polynomial.C (fun z => Polynomial.C (TcV.pt qK.val qK.inv z).val + Polynomial.X * Polynomial.C (D (TcV.pt qK.val qK.inv z)).val) f0).coeff 1 = 0 at hder0
        rw [hcoeff1] at hder0
        have hdiag_eq : ((Xmat * ptK.val - ptK.val * Xmat) i j).val =
            (Xmat i j).val * ((tB ^ e j : Bˣ).val - (tB ^ e i : Bˣ).val) := by
          have hpv (a b) : (ptK.val a b).val = WY.pt e tB a b :=
            (congrArg (fun M : Matrix (Fin n) (Fin n) B => M a b) (congrArg Units.val hptK_eq)).trans
              (congrArg (fun M : Matrix (Fin n) (Fin n) B => M a b) hptv)
          change K.val (∑ k, Xmat i k * ptK.val k j - ∑ k, ptK.val i k * Xmat k j) = _
          rw [map_sub, map_sum, map_sum]; simp_rw [map_mul]
          change ∑ k, (Xmat i k).val * (ptK.val k j).val - ∑ k, (ptK.val i k).val * (Xmat k j).val = _
          simp only [hpv, WY.pt, Matrix.diagonal_apply]
          simp only [mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq,
            Finset.mem_univ, ↓reduceIte]
          ring
        rw [hdiag_eq] at hder0
        have hdiff_ne : (tB ^ e j : Bˣ).val - (tB ^ e i : Bˣ).val ≠ 0 := by
          intro h0
          have heq := sub_eq_zero.mp h0
          apply htne
          have : (tB ^ (e j - e i) : Bˣ).val = 1 := by
            rw [Units.val_zpow_eq_zpow_val, zpow_sub₀ (Units.ne_zero tB),
              ← Units.val_zpow_eq_zpow_val, ← Units.val_zpow_eq_zpow_val, heq,
              div_self (Units.ne_zero _)]
          have hnn : 0 ≤ e j - e i := by omega
          rw [← Int.toNat_of_nonneg hnn, zpow_natCast, Units.val_pow_eq_pow_val] at this
          exact this
        exact congrArg Subtype.val (K.val.injective (by simpa using (mul_eq_zero.mp hder0).resolve_right hdiff_ne))
    have hDu0 : Du = 0 := by
      have : uK.val * Xmat = Du := by
        simp only [Xmat, ← Matrix.mul_assoc, uK.val_inv, Matrix.one_mul]
      rw [← this, hX0, Matrix.mul_zero]
    obtain ⟨ij, _, hx0_eq⟩ := Finset.mem_image.mp hx0s
    apply hDx0
    have := congrArg (fun M : Matrix (Fin n) (Fin n) K => M ij.1 ij.2) hDu0
    have hval : (uK.val ij.1 ij.2).val = uM.val ij.1 ij.2 := congrArg (fun M : Matrix (Fin n) (Fin n) B => M ij.1 ij.2) (congrArg Units.val huK_eq)
    have heq : (⟨x0, hx0K⟩ : K) = uK.val ij.1 ij.2 := Subtype.ext (hx0_eq.symm.trans hval.symm)
    rw [heq]; exact this
  -- Set a0 := wc * uM!
  refine ⟨wc * uM, G.mul_mem hwcG huMG, hwcS.mul huMSep, ?_, ?_⟩
  · intro x hxG
    have h1 : wc * uM = g0 * gq⁻¹ := by
      have := congrArg (wc * ·) hrel
      rw [mul_inv_cancel_left] at this
      have := congrArg (· * gq⁻¹) this
      simpa [mul_assoc] using this.symm
    have h2 : (wc * uM)⁻¹ = gq * g0⁻¹ := by simpa [show (wc * uM)⁻¹ = uM⁻¹ * wc⁻¹ by group, show (g0 * gq⁻¹)⁻¹ = gq * g0⁻¹ by group] using congrArg Inv.inv h1
    rw [hQ0 x hxG]
    have hconj : (wc * uM)⁻¹ * x * (wc * uM) = gq * (g0⁻¹ * x * g0) * gq⁻¹ := by
      calc (wc * uM)⁻¹ * x * (wc * uM)
        = (gq * g0⁻¹) * x * (g0 * gq⁻¹) := by rw [h2, h1]
        _ = gq * (g0⁻¹ * x * g0) * gq⁻¹ := by group
    rw [hconj]
    constructor
    · intro hxP
      exact (parabSub G e).mul_mem ((parabSub G e).mul_mem hqMG hxP) ((parabSub G e).inv_mem hqMG)
    · intro hxP
      have := (parabSub G e).mul_mem ((parabSub G e).mul_mem ((parabSub G e).inv_mem hqMG) hxP) hqMG
      simpa [mul_assoc] using this
  · intro x hxG
    have h1 : wc * uM = g0 * gq⁻¹ := by
      have := congrArg (wc * ·) hrel
      rw [mul_inv_cancel_left] at this
      have := congrArg (· * gq⁻¹) this
      simpa [mul_assoc] using this.symm
    have h2 : (wc * uM)⁻¹ = gq * g0⁻¹ := by simpa [show (wc * uM)⁻¹ = uM⁻¹ * wc⁻¹ by group, show (g0 * gq⁻¹)⁻¹ = gq * g0⁻¹ by group] using congrArg Inv.inv h1
    rw [hN0 x hxG]
    have hconj : (wc * uM)⁻¹ * x * (wc * uM) = gq * (g0⁻¹ * x * g0) * gq⁻¹ := by
      calc (wc * uM)⁻¹ * x * (wc * uM)
        = (gq * g0⁻¹) * x * (g0 * gq⁻¹) := by rw [h2, h1]
        _ = gq * (g0⁻¹ * x * g0) * gq⁻¹ := by group
    rw [hconj]
    constructor
    · intro hxN
      exact (radSub_normal_parabSub e).2 gq hqMG _ hxN
    · intro hxN
      have := (radSub_normal_parabSub e).2 gq⁻¹ ((parabSub G e).inv_mem hqMG) _ hxN
      simpa [mul_assoc] using this

lemma find_sep_chart_general (p : ℕ) [Fact p.Prime] [CharP F p] [CharP B p] [Infinite F]
    (hdense : ∀ f : MvPolynomial (TcV.Z n) B,
      (∃ g ∈ G, eval (TcV.pt g.val g.inv) f ≠ 0) →
      ∃ g ∈ G, (∀ i j, IsSeparable F (g.val i j)) ∧ eval (TcV.pt g.val g.inv) f ≠ 0)
    (hm : Shape G w D) (b0 : TcV.X r)
    {Q N : Subgroup (Matrix (Fin n) (Fin n) B)ˣ} (hQG : Q ≤ G)
    (hsepQ : ∀ f : MvPolynomial (TcV.Z n) B,
      (∀ g ∈ Q, eval (TcV.pt g.val g.inv) f = 0) →
      f ∈ Ideal.span {q : MvPolynomial (TcV.Z n) B |
        (∀ g ∈ Q, eval (TcV.pt g.val g.inv) q = 0) ∧
        ∀ s, IsSeparable F (q.coeff s)})
    {g0 : (Matrix (Fin n) (Fin n) B)ˣ} (hg0 : g0 ∈ G)
    (hQ0 : ∀ x ∈ G, x ∈ Q ↔ g0⁻¹ * x * g0 ∈ parabSub G (degree w b0))
    (hN0 : ∀ x ∈ G, x ∈ N ↔ g0⁻¹ * x * g0 ∈ radSub G (degree w b0)) :
    ∃ a0 : (Matrix (Fin n) (Fin n) B)ˣ, a0 ∈ G ∧ RPar.sep F a0.val ∧
      (∀ x ∈ G, x ∈ Q ↔ a0⁻¹ * x * a0 ∈ parabSub G (degree w b0)) ∧
      (∀ x ∈ G, x ∈ N ↔ a0⁻¹ * x * a0 ∈ radSub G (degree w b0)) := by
  exact find_sep_chart_of_co p hdense hm.closed (degree w b0) (hm.co b0)
    hQG hsepQ hg0 hQ0 hN0

end SepChartGeneral
end
end IRPC




namespace IPW
open ResearchSupport.Defs.Ramanujan.C3 MvPolynomial
variable {B : Type} [Field B] {n : ℕ}
variable (a : (Matrix (Fin n) (Fin n) B)ˣ) {H K : Subgroup (Matrix (Fin n) (Fin n) B)ˣ}
abbrev tw (a : (Matrix (Fin n) (Fin n) B)ˣ) (H : Subgroup (Matrix (Fin n) (Fin n) B)ˣ) := H.map (MulAut.conj a).toMonoidHom
lemma mt (x : (Matrix (Fin n) (Fin n) B)ˣ) : x ∈ tw a H ↔ a⁻¹ * x * a ∈ H := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    simpa [mul_assoc] using hy
  · intro hx
    exact ⟨_, hx, by dsimp; group⟩
lemma back (H : Subgroup (Matrix (Fin n) (Fin n) B)ˣ) : tw a⁻¹ (tw a H) = H := by
  ext x
  rw [mt, mt, inv_inv]
  simp [mul_assoc]
lemma monoT (h : H ≤ K) : tw a H ≤ tw a K := Subgroup.map_mono h
lemma closedT (hc : ZClosed H) : ZClosed (tw a H) := by
  intro x hx
  apply (mt a x).mpr
  apply hc
  intro f hf
  have hh (z : (Matrix (Fin n) (Fin n) B)ˣ) : entriesInv z = TcV.pt z.val z.inv := rfl
  have h := hx (bind₁ (IRPC.conjVars a⁻¹) f) fun y hy => by
    rw [hh,IRPC.eval_conjVars,inv_inv]
    exact hf _ ((mt a _).mp hy)
  rwa [hh,IRPC.eval_conjVars,inv_inv] at h
lemma irrT (hi : ZIrreducible H) : ZIrreducible (tw a H) := by
  rintro f g ⟨_,⟨x,hx,rfl⟩,hf⟩ ⟨_,⟨y,hy,rfl⟩,hg⟩
  obtain ⟨z,hz,hf',hg'⟩ := hi (bind₁ (IRPC.conjVars a) f) (bind₁ (IRPC.conjVars a) g)
    ⟨x,hx,by change eval (TcV.pt x.val x.inv) _ ≠ 0;rw [IRPC.eval_conjVars];exact hf⟩
    ⟨y,hy,by change eval (TcV.pt y.val y.inv) _ ≠ 0;rw [IRPC.eval_conjVars];exact hg⟩
  change eval (TcV.pt z.val z.inv) _ ≠ 0 at hf' hg'
  rw [IRPC.eval_conjVars] at hf' hg'
  exact ⟨_,⟨z,hz,rfl⟩,hf',hg'⟩
lemma solvT (hs : Group.IsSolvable H) : Group.IsSolvable (tw a H) :=
  Group.isSolvable_of_surjective (f := ((MulAut.conj a).subgroupMap H).toMonoidHom)
    ((MulAut.conj a).subgroupMap H).surjective
lemma borelT (h : IsBorelOf H K) : IsBorelOf (tw a H) (tw a K) := by
  obtain ⟨hl,hc,hi,hs,hm⟩ := h
  refine ⟨monoT a hl,closedT a hc,irrT a hi,solvT a hs,?_⟩
  intro C hl' hr' hc' hi' hs'
  have l := monoT a⁻¹ hl'
  have r := monoT a⁻¹ hr'
  rw [back] at l r
  have h := congrArg (tw a) (hm _ l r (closedT _ hc') (irrT _ hi') (solvT _ hs'))
  rwa [show tw a (tw a⁻¹ C) = C by simpa using back a⁻¹ C] at h
def un (H K : Subgroup (Matrix (Fin n) (Fin n) B)ˣ) := H ≤ K ∧ ZClosed H ∧ ZIrreducible H ∧ NormalIn H K ∧
    ∀ x ∈ H, (x.val - 1)^n = 0
lemma uniT (h : un H K) : un (tw a H) (tw a K) := by
  obtain ⟨hl,hc,hi,hn,hu⟩ := h
  refine ⟨monoT a hl,closedT a hc,irrT a hi,⟨monoT a hl,?_⟩,?_⟩
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact ⟨_, hn.2 x hx y hy, by rw [map_mul,map_mul,map_inv]⟩
  · rintro _ ⟨x,hx,rfl⟩
    change (a.val * x.val * (a⁻¹).val - 1)^n = 0
    rw [show a.val * x.val * (a⁻¹).val - 1 = a.val * (x.val - 1) * (a⁻¹).val by
        rw [mul_sub,sub_mul,mul_one,Units.mul_inv], Units.conj_pow, hu x hx,mul_zero,zero_mul]
lemma maxT (hm : ∀ D, un D K → D ≤ H) : ∀ D, un D (tw a K) → D ≤ tw a H := by
  intro D hd
  have h := uniT a⁻¹ hd
  rw [back] at h
  have t := monoT a (hm _ h)
  rwa [show tw a (tw a⁻¹ D) = D by simpa using back a⁻¹ D] at t
end IPW

open IPW
set_option maxHeartbeats 3200000 in
theorem Conjectures.LanglandsBridges.V4IntrinsicParabolicRadicalWeights : (by
  classical
  exact
    ∀ (p n:ℕ) [Fact p.Prime] (F:Type) [Field F]
      [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F],
    let B:=AlgebraicClosure F
    let I:=Fin n
    let M:=Matrix I I B
    let Z:=Bool × I × I
    let pt:=fun (x:Mˣ) (i:Z)=>if i.1 then x.val i.2.1 i.2.2 else x.inv i.2.1 i.2.2
    let zero:=fun (H:Subgroup Mˣ) (f:MvPolynomial Z B)=>∀ x∈H,MvPolynomial.eval (pt x) f=0
    let closed:=fun H:Subgroup Mˣ=>∀ x:Mˣ,(∀ f,zero H f → MvPolynomial.eval (pt x) f=0) → x∈H
    let conn:=fun H:Subgroup Mˣ=>∀ f g,zero H (f*g) → zero H f ∨ zero H g
    let sep:=fun H:Subgroup Mˣ=>∀ f,zero H f →
      f∈Ideal.span {q | zero H q ∧ ∀ i,IsSeparable F (q.coeff i)}
    ∀ G P:Subgroup Mˣ,0<n → closed G → conn G → sep G →
    (∀ N:Subgroup G,N.Normal → (∀ x∈N,(x.val.val-1)^n=0) → N=⊥) →
    P < G → closed P → sep P →
    let solv:=fun H:Subgroup Mˣ=>H ≤ G ∧ closed H ∧ conn H ∧ Group.IsSolvable H
    (∃ D:Subgroup Mˣ,D ≤ P ∧ solv D ∧ ∀ H,solv H → D ≤ H → H=D) →
    let unip:=fun N:Subgroup Mˣ=>N ≤ P ∧ closed N ∧ conn N ∧
      (∀ x∈P,∀ y∈N,x*y*x⁻¹∈N) ∧ ∀ x∈N,(x.val-1)^n=0
    ∃ (N:Subgroup Mˣ) (c:Mˣ) (e:I→ℤ),
    unip N ∧ (∀ D,unip D → D ≤ N) ∧
    (∀ i j,IsSeparable F (c.val i j)) ∧
    (∀ t:Bˣ,∃ x∈G,x.val=c.val * Matrix.diagonal (fun i=>t.val ^ e i) * c.inv) ∧
    ∀ x∈G,let a:=c.inv*x.val*c.val
      (x∈P ↔ (∀ i j,e i < e j → a i j=0)) ∧
      (x∈N ↔ (∀ i j,e i ≤ e j → a i j=(1:M) i j))) := by
  classical
  intro p n hp F _ _ _ B I M Z pt zero closed conn sep G P hn hcl hirr hsep hred
    hPG hPcl hPsep solv hbor unip
  let : CharP (RatFunc (ZMod p)) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (RatFunc (ZMod p))).injective p
  let : CharP F p :=
    charP_of_injective_algebraMap (algebraMap (RatFunc (ZMod p)) F).injective p
  let : CharP B p :=
    charP_of_injective_algebraMap (algebraMap F B).injective p
  let : Infinite (RatFunc (ZMod p)) :=
    Infinite.of_injective (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)))
      (IsFractionRing.injective _ _)
  let : Infinite F :=
    Infinite.of_injective (algebraMap (RatFunc (ZMod p)) F)
      (algebraMap (RatFunc (ZMod p)) F).injective
  have hent_eq (x : (M)ˣ) : ResearchSupport.Defs.Ramanujan.C3.entriesInv x = TcV.pt x.val x.inv :=
    funext fun ⟨b', i, j⟩ => by cases b' <;> rfl
  have hconn_iff (H : Subgroup (M)ˣ) :
      conn H ↔ ResearchSupport.Defs.Ramanujan.C3.ZIrreducible H := by
    constructor
    · intro hc f1 f2 ⟨h1, hh1, hf1⟩ ⟨h2, hh2, hf2⟩
      by_contra! hall
      have hmul0 : zero H (f1 * f2) := fun x hx => by
        rw [map_mul]
        by_cases h1x : MvPolynomial.eval (pt x) f1 = 0
        · rw [h1x, zero_mul]
        · have hne1 : MvPolynomial.eval (ResearchSupport.Defs.Ramanujan.C3.entriesInv x) f1 ≠ 0 := by
            rw [hent_eq]; exact h1x
          have h02 := hall x hx hne1
          rw [hent_eq] at h02
          change MvPolynomial.eval (pt x) f1 * MvPolynomial.eval (TcV.pt x.val x.inv) f2 = 0
          rw [h02, mul_zero]
      rcases hc f1 f2 hmul0 with hz1 | hz2
      · exact hf1 (by rw [hent_eq]; exact hz1 h1 hh1)
      · exact hf2 (by rw [hent_eq]; exact hz2 h2 hh2)
    · intro hi f1 f2 hmul
      by_cases hz1 : zero H f1
      · exact Or.inl hz1
      · by_cases hz2 : zero H f2
        · exact Or.inr hz2
        · exfalso
          have h1 : ∃ h ∈ H, MvPolynomial.eval (pt h) f1 ≠ 0 := by
            by_contra! h; exact hz1 h
          have h2' : ∃ h ∈ H, MvPolynomial.eval (pt h) f2 ≠ 0 := by
            by_contra! h; exact hz2 h
          obtain ⟨h1, hh1, hf1⟩ := h1
          obtain ⟨h2', hh2, hf2⟩ := h2'
          obtain ⟨x, hx, hx1, hx2⟩ := hi f1 f2
            ⟨h1, hh1, by rwa [hent_eq]⟩ ⟨h2', hh2, by rwa [hent_eq]⟩
          exact mul_ne_zero (by rwa [hent_eq] at hx1) (by rwa [hent_eq] at hx2)
            (by rw [← map_mul]; exact hmul x hx)
  have hu (L : Subgroup Mˣ) : unip L ↔ un L P := by
    constructor
    · rintro ⟨hl,hc,hi,hn',hx⟩
      exact ⟨hl,hc,(hconn_iff _).mp hi,⟨hl,hn'⟩,hx⟩
    · rintro ⟨hl,hc,hi,hn',hx⟩
      exact ⟨hl,hc,(hconn_iff _).mpr hi,hn'.2,hx⟩
  obtain ⟨r,D,h2,huniq,hrefl,hno2,c,w,hc,hci,hm⟩ := intrinsicModel p n F G hcl hirr hsep hred
  obtain ⟨h,hreg⟩ := intrinsicRegular D h2
  obtain ⟨Tc,ht⟩ := IRPC.shape_torus hm
  obtain ⟨D₀,hD₀P,hD₀_solv,hD₀_max⟩ := hbor
  have hb : ResearchSupport.Defs.Ramanujan.C3.IsBorelOf D₀ G :=
    ⟨hD₀_solv.1, hD₀_solv.2.1, (hconn_iff D₀).mp hD₀_solv.2.2.1, hD₀_solv.2.2.2,
      fun C hDC hCG hCcl hCir hCsolv =>
        hD₀_max C ⟨hCG, hCcl, (hconn_iff C).mpr hCir, hCsolv⟩ hDC⟩
  let K := tw c G
  let Q := tw c P
  have hQG : Q ≤ K := monoT c hPG.le
  obtain ⟨g,hg,he⟩ := IRPC.borel_conj_std hm hreg ht (borelT c hb)
  have hl : tw g⁻¹ Q ≤ K := by
    rintro _ ⟨y,hy,rfl⟩
    exact K.mul_mem (K.mul_mem (K.inv_mem hg) (hQG hy)) hg
  have hB : IRPC.parabSub K (RPar.Roots.degree w h) ≤ tw g⁻¹ Q := by
    intro x hx
    rw [IPW.mt,inv_inv]
    apply monoT c hD₀P
    change _ ∈ tw c D₀
    rw [he]
    exact ⟨x,hx,rfl⟩
  obtain ⟨b0,_,hQe⟩ := IRPC.std_parabolic_classify hm hreg hrefl h2 huniq hno2 ht hl
    (closedT g⁻¹ (closedT c hPcl)) hB
  let e := RPar.Roots.degree w b0
  let P0 := IRPC.parabSub K e
  let N0 := IRPC.radSub K e
  have hQ0 : ∀ x ∈ K, x ∈ Q ↔ g⁻¹ * x * g ∈ P0 := by
    intro x _
    change x ∈ Q ↔ g⁻¹ * x * g ∈ IRPC.parabSub K (RPar.Roots.degree w b0)
    rw [← hQe, IPW.mt g⁻¹, inv_inv]
    simp [mul_assoc]
  have hd := intrinsicDense (F := F) p G hcl hirr hsep
  obtain ⟨a0,ha0,haS,hQa,_⟩ := IRPC.find_sep_chart_general p
    (IRPC.dense_conj (a := c) (G := G) hc hd) hm b0 hQG
    (IRPC.sep_ideal_conj (a := c) (Q := P) hc hPsep) hg hQ0
    (N := tw g N0) (fun x _ => IPW.mt g x)
  let a : Mˣ := c⁻¹ * a0
  have hK : K = tw a⁻¹ G := by
    ext x
    rw [IPW.mt a⁻¹,inv_inv]
    have hh : a*x*a⁻¹ ∈ G ↔ a0*x*a0⁻¹ ∈ K := by
      rw [show K = tw c G from rfl, IPW.mt]
      dsimp [a]
      simp [mul_assoc]
    rw [hh]
    exact ⟨fun hx => K.mul_mem (K.mul_mem ha0 hx) (K.inv_mem ha0),
      fun hx => by simpa [mul_assoc] using K.mul_mem (K.mul_mem (K.inv_mem ha0) hx) ha0⟩
  have hact (x : Mˣ) : x ∈ G ↔ a⁻¹*x*a ∈ K := by
    rw [hK,IPW.mt,inv_inv]
    simp [mul_assoc]
  have heP : P = tw a P0 := by
    ext x
    rw [IPW.mt]
    by_cases hx : x ∈ G
    · have hh := hQa (c*x*c⁻¹) ⟨x,hx,rfl⟩
      change c*x*c⁻¹ ∈ tw c P ↔ a0⁻¹ * (c*x*c⁻¹) * a0 ∈ P0 at hh
      rw [IPW.mt] at hh
      simpa [a,mul_assoc] using hh
    · exact iff_of_false (fun hy => hx (hPG.le hy)) (fun hy => hx ((hact x).mpr hy.1))
  have hs : RPar.sep F a.val := hci.mul haS
  obtain ⟨hn0,hmax⟩ := IRPC.radical_spec hm hreg hrefl h2 huniq hno2 ht b0
  refine ⟨tw a N0, a, e, (hu _).mpr ?_, ?_, fun i j => hs i j,
    intrinsicPowers a hK (hm.co b0), ?_⟩
  · rw [heP]
    exact uniT a hn0
  · intro L hL
    have hL' := (hu L).mp hL
    rw [heP] at hL'
    exact maxT a (H := N0) (K := P0) hmax L hL'
  · intro x hx
    dsimp only
    rw [heP,IPW.mt,IPW.mt]
    have hy := (hact x).mp hx
    exact ⟨⟨fun h' => h'.2, fun h' => ⟨hy,h'⟩⟩,⟨fun h' => h'.2,fun h' => ⟨hy,h'⟩⟩⟩
