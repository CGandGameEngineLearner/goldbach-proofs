import Mathlib
import Conjectures.LanglandsBridges.V4CuspidalSupportTraceInduction.Support.Satake
import Conjectures.LanglandsBridges.V4StandardLeviAutomorphicInduction.Height
import Conjectures.LanglandsBridges.V4CuspidalSupportTraceInduction.Support.Radical

-- From wgyhm, Goldbach 5ab07982a0, Apache-2.0. Relocated support module for this proof.
/-!
Normalize the constant term by block degrees. Its right translates retain
the prescribed good-place spherical eigenvalues.
-/

section
/- For an inner form the entries need not descend without a twist.
A determinant on a central weight space does. It is unchanged both by
the cocycle in the descent datum and by each local change of chart. -/
namespace DualSupport.DuSat
noncomputable section
open ResearchSupport.Defs.Ramanujan SatakeData
open EisMod (pad bd bd_one bd_map bd_perm bd_cont bd_ring)
open scoped Classical
variable {F k : Type} [Field F] [Field k] {n r : ℕ}
    {V : Place F → ValuationSubring (TMA.B F)}
    {u : Fin n → Lattice r} {τ : W F n} {L : Subgroup (GM n k)}
    {A : Data F n r} {C : Sites V n} {z : Lattice r}

section
variable {E : Type} [Field E] (w : Fin n → ℤ) (a : ℤ)

def projector : M n E := Matrix.diagonal (fun i => if w i = a then 1 else 0)

lemma pad_eq (x : M n E) :
    pad w a x = 1 + projector w a * (x-1) := by
  ext i j
  simp only [pad,Matrix.of_apply,Matrix.add_apply,projector,Matrix.diagonal_mul,Matrix.sub_apply]
  split <;> simp

lemma projector_comm (y : M n E) (hy : ∀ i j, w i ≠ w j → y i j = 0) :
    projector w a * y = y * projector w a := by
  ext i j
  simp only [projector,Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases h : w i = w j
  · rw [h,mul_comm]
  simp [hy i j h]

lemma bd_conj (y : GM n E) (hy : ∀ i j, w i ≠ w j → y.val i j = 0) (x : M n E) :
    bd w a (y.val*x*y.inv) = bd w a x := by
  have he : pad w a (y.val*x*y.inv) = y.val * pad w a x * y.inv := by
    have hsub : y.val*x*y.inv-1 = y.val*(x-1)*y.inv := by
      rw [mul_sub,mul_one,sub_mul,y.val_inv]
    rw [pad_eq,pad_eq,hsub,mul_add,mul_one,add_mul,y.val_inv,
      ←mul_assoc (projector w a) _ y.inv,←mul_assoc (projector w a) _ (x-1),
      projector_comm _ _ y.val hy,mul_assoc y.val (projector w a) (x-1)]
  rw [bd,he,Matrix.det_mul,Matrix.det_mul,mul_right_comm,←Matrix.det_mul,
    y.val_inv,Matrix.det_one,one_mul]
  rfl

end

lemma rational_bd (ha : Pinned A u τ L) (hz : ∀ d ∈ A.D, pairing d.1 z = 0)
    (hs : A.fixed z) (a : ℤ) {x : M n (TMA.B F)} (hx : A.ds x) :
    ∃ b : F, algebraMap F (TMA.B F) b = bd (grade A.w z) a x := by
  apply TMA.rational
  · apply mem_separableClosure_iff.mp
    exact bd_ring _ _ (separableClosure F (TMA.B F)).toSubalgebra.toSubring x
      (fun i j => mem_separableClosure_iff.mpr (hx.1 i j))
  intro g
  let s := (A.σ g)⁻¹
  have hperm (i) : grade A.w z (s i) = grade A.w z i := by
    exact (hs g (s i)).symm.trans (congrArg (grade A.w z) ((A.σ g).apply_symm_apply i))
  have hmem := USieg.central_entries ha.equations ha.modelG z hz (RingHom.id _)
      ((ha.equations _).mp (A.d g).property)
  have he := hx.2 g
  rw [Data.tw_eq] at he
  change (A.d g).val.val * ((x.map g.toRingEquiv.toRingHom).submatrix s s) * (A.d g).val.inv = x at he
  have h := congrArg (bd (grade A.w z) a) he
  rw [bd_conj _ _ _ hmem,bd_perm _ _ _ _ hperm] at h
  exact (bd_map _ _ g.toRingEquiv.toRingHom _).trans h

lemma local_bd (ha : Pinned A u τ L) (hv : Valid A C)
    (hz : ∀ d ∈ A.D, pairing d.1 z = 0) (hs : A.fixed z)
    (a : ℤ) (v : Place F) (x : C.H v) :
    bd (grade A.w z) a x.val.val ∈ closure (Set.range (TMA.emb (V v))) := by
  let j := C.j v
  have hj := USieg.central_entries ha.equations ha.modelG z hz (TMA.coeV (V v)) (hv.chart v).1
  have hx := ((hv.subgroup v) _).mp x.property
  have h : bd (grade A.w z) a (j.inv*x.val.val*j.val) = bd (grade A.w z) a x.val.val := by
    rw [←bd_conj _ _ j hj (j.inv*x.val.val*j.val)]
    simp only [←mul_assoc,j.val_inv,one_mul,mul_assoc _ j.val j.inv,mul_one]
  rw [←h]
  apply map_mem_closure (bd_cont _ _) hx.2
  rintro y ⟨b,hb,hy⟩
  obtain ⟨q,hq⟩ := rational_bd ha hz hs a hb
  refine ⟨q,?_⟩
  change TMA.coeV (V v) (algebraMap _ _ q) = _
  rw [hq,bd_map,show y = b.map (TMA.coeV (V v)) from Matrix.ext hy]

lemma adele_bd (ha : Pinned A u τ L) (hv : Valid A C)
    (hz : ∀ d ∈ A.D, pairing d.1 z = 0) (hs : A.fixed z)
    (a : ℤ) {x : C.Ad} (hx : C.rat A x) :
    ∃ b : F, ∀ v, TMA.emb (V v) b = bd (grade A.w z) a (x v).val.val := by
  obtain ⟨y,hy,he⟩ := hx
  obtain ⟨b,hb⟩ := rational_bd ha hz hs a hy
  refine ⟨b,fun v => ?_⟩
  have hj := USieg.central_entries ha.equations ha.modelG z hz (TMA.coeV (V v)) (hv.chart v).1
  change TMA.coeV (V v) (algebraMap _ _ b) = _
  rw [hb,bd_map,he,bd_conj _ _ _ hj]
  rfl

end
end DualSupport.DuSat
end

section
/- The charge calculation of EisCharge only needs descent of each
individual block determinant and the product formula for its rational
values.  We use those hypotheses for arbitrary local inner charts. -/
namespace DualSupport.DuSat.Degree
noncomputable section
open EisMod
open SatakeData ResearchSupport.Defs.Ramanujan
open ResearchSupport.Defs.Ramanujan.C3 hiding Place
open InnerTransport.Pure InnerTransport.Pure.Reduction GRSingle EisFlag EisSat USieg
open scoped Classical
variable {n r : ℕ} {F : Type} [Field F]
    {V : Place F → ValuationSubring (TMA.B F)}
    {H : ∀ v, Subgroup (TMA.U (Fin n) (TMA.E (V v)))}
    {K : ∀ v, Subgroup ↥(H v)}
    {u : Fin n → ℤ} {rat : Ad K → Prop}

structure Blocks (u : Fin n → ℤ) (K : ∀ v, Subgroup ↥(H v)) (rat : Ad K → Prop) : Prop where
  diag : ∀ v (x : H v) i j, u i ≠ u j → x.val.val i j = 0
  loc : ∀ a v (x : H v), bd u a x.val.val ∈ closure (Set.range (TMA.emb (V v)))
  principal : ∀ a {x : Ad K}, rat x → ∃ b : F, ∀ v, TMA.emb (V v) b = bd u a (x v).val.val
  integral : ∀ v, Integral (K v) (TMA.O (V v))
  cmp : ∀ v : Place F, IsCompact (LocalIntegers v : Set (LocalField v))

variable (k : Type) [Field k] [Finite k] [Algebra k F]
    (hv : ∀ v, (V v).comap (algebraMap F (TMA.B F)) = v.val)
    (hs : Blocks u K rat)

include hs

lemma bd_ne (a : ℤ) (v : Place F) (x : H v) : bd u a x.val.val ≠ 0 := by
  have he := bd_mul u a (y := (x⁻¹).val.val) (hs.diag v x)
  rw [← Units.val_mul,← Subgroup.coe_mul,mul_inv_cancel,Subgroup.coe_one,Units.val_one,bd_one] at he
  exact left_ne_zero_of_mul (he.symm.trans_ne one_ne_zero)

lemma amt_mul (a : ℤ) (v : Place F) (x y : H v) :
    amount k hv u a v (x*y) = amount k hv u a v x + amount k hv u a v y := by
  unfold amount
  rw [Subgroup.coe_mul,Units.val_mul,bd_mul u a (hs.diag v x),
    valu_mul k (hv v) (hs.cmp v) (hs.loc a v x)
      (hs.loc a v y) (bd_ne hs a v x) (bd_ne hs a v y),add_mul]

lemma amt_nonneg (a : ℤ) (v : Place F) (x : H v) (hx : x ∈ K v) :
    0 ≤ amount k hv u a v x := by
  refine mul_nonneg (valu_nonneg k (hv v) (hs.cmp v) (hs.loc a v x)
    (bd_ne hs a v x) ?_) (Int.natCast_nonneg _)
  exact bd_ring u a (TMA.O (V v)).toSubring x.val.val (fun i j => ((hs.integral v x).mp hx i j).1)

lemma amt_zero (a : ℤ) (v : Place F) (x : H v) (hx : x ∈ K v) :
    amount k hv u a v x = 0 := by
  have h₁ := amt_nonneg k hv hs a v x hx
  have h₂ := amt_nonneg k hv hs a v x⁻¹ ((K v).inv_mem hx)
  have he := amt_mul k hv hs a v x x⁻¹
  rw [mul_inv_cancel] at he
  have h0 : amount k hv u a v (1 : H v) = 0 := by
    rw [amount,Subgroup.coe_one,Units.val_one,bd_one,valu_one,zero_mul]
  omega

lemma amt_support (a : ℤ) (x : Ad K) :
    Function.HasFiniteSupport (fun v => amount k hv u a v (x v)) := by
  apply (Filter.eventually_cofinite (p := fun v => amount k hv u a v (x v) = 0)).mp
  exact x.2.mono fun v hx => amt_zero k hv hs a v (x v) hx

lemma amt_rat [AlgebraicCurve.IsCurveOver k F] (a : ℤ) {x : Ad K}
    (hx : rat x) (v₀ : Place F) :
    (∑ᶠ v, amount k hv u a v (x v)) = 0 := by
  obtain ⟨b,eh⟩ := hs.principal a hx
  have hne : b ≠ 0 := by
    intro hb'
    apply bd_ne hs a v₀ (x v₀)
    rw [← eh,hb',map_zero]
  rw [← prod_formula k b hne]
  exact finsum_congr fun v => by rw [amount,← eh,valu_emb]

lemma amt_single (a : ℤ) (v : Place F) (x : H v) :
    (∑ᶠ w, amount k hv u a w (RestrictedProduct.mulSingle K v x w)) = amount k hv u a v x := by
  rw [finsum_eq_single _ v,RestrictedProduct.mulSingle_eq_same]
  intro w hw
  rw [RestrictedProduct.mulSingle_eq_of_ne K _ hw]
  exact amt_zero k hv hs a w 1 (K w).one_mem

lemma charge_mul (v : Place F) (x y : H v) :
    charge k hv u v (x*y) = charge k hv u v x + charge k hv u v y := by
  simp only [charge,amt_mul k hv hs,mul_add,Finset.sum_add_distrib]

lemma charge_unit (v : Place F) (x : H v) (hx : x ∈ K v) :
    charge k hv u v x = 0 := by
  simp [charge,fun a => amt_zero k hv hs a v x hx]

lemma weight_mul (x y : Ad K) :
    EisMod.weight k hv u (x*y) = EisMod.weight k hv u x + EisMod.weight k hv u y := by
  unfold EisMod.weight
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← mul_add,← finsum_add_distrib (amt_support k hv hs a x) (amt_support k hv hs a y)]
  exact congrArg (a * ·) (finsum_congr fun v => amt_mul k hv hs a v _ _)

lemma weight_unit (x : Ad K) (hx : ∀ v, x v ∈ K v) :
    EisMod.weight k hv u x = 0 := by
  simp [EisMod.weight,fun a v => amt_zero k hv hs a v (x v) (hx v)]

lemma weight_single (v : Place F) (x : H v) :
    EisMod.weight k hv u (RestrictedProduct.mulSingle K v x) = charge k hv u v x := by
  simp only [EisMod.weight,charge,amt_single k hv hs]

lemma weight_rat [AlgebraicCurve.IsCurveOver k F] (v₀ : Place F) (x : Ad K)
    (hx : rat x) : EisMod.weight k hv u x = 0 := by
  simp [EisMod.weight,fun a => amt_rat k hv hs a hx v₀]

lemma charge_upper {w : Fin n → Lattice r} {h e : Lattice r} (v : Place F)
    {t : TMA.E (V v)} (ht : EisSat.unif (V v) t)
    {b : H v} (hb : SatakeSection.Upper t w h b e) :
    charge k hv u v b = (∑ i, grade w e i * u i) * (Order.curve v k).deg := by
  unfold charge
  rw [← block_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [amount,bd_upper _ _ ht.2.1 hb,valu_uniform k (hv v) (hs.cmp v) ht,mul_assoc]

end
end DualSupport.DuSat.Degree
end

section
namespace DualSupport.DuSat
noncomputable section
open ResearchSupport.Defs.Ramanujan SatakeData
open ResearchSupport.Defs.Ramanujan.C3 hiding Place pairing
open InnerTransport.Pure InnerTransport.Pure.Reduction GRSingle
open EisMod (charge gram_sum grade_central grade_fixed out out_eq root_choice scale)
open scoped Classical
variable {F k : Type} [Field F] [Field k] {n r : ℕ}
    {V : Place F → ValuationSubring (TMA.B F)}
    {u : Fin n → Lattice r} {τ : W F n} {L L₀ : Subgroup (GM n k)}
    {A A₀ : Data F n r} {C₀ : Sites V n} {c : Lattice r}

def factor {G : Type} [Group G] (b : ℂ) (hb : b ≠ 0) (d : G → ℤ)
    (hd : ∀ x y, d (x*y) = d x + d y) : G →* ℂ where
  toFun x := b ^ (-d x)
  map_one' := by
    have h := hd 1 1
    rw [one_mul] at h
    rw [show d 1 = 0 by omega,neg_zero,zpow_zero]
  map_mul' x y := by rw [hd,neg_add,zpow_add₀ hb]

/- The normalizing factor on an inner Levi.  At a good place it is the
ratio of the normalized spherical sections for the two root systems. -/
set_option maxHeartbeats 1600000 in
theorem modulus (p : ℕ) [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F]
    [FunctionField (ZMod p) F] (ha : Pinned A u τ L)
    (ha₀ : Pinned A₀ u τ L₀) (hv₀ : Valid A₀ C₀)
    (hw : A₀.w = A.w) (hσ : A₀.σ = A.σ) (hc : A.fixed c)
    (hdom : Cartan.Dominant A.D A.h c)
    (hd : A₀.D = A.D.filter (fun d => pairing d.1 c = 0)) :
    ∃ (δ : ∀ v, C₀.H v →* ℂ) (Δ : C₀.Ad →* ℂ),
      (∀ v x, x ∈ C₀.K v → δ v x = 1) ∧
      (∀ a : C₀.Ad, (∀ v, a v ∈ C₀.K v) → Δ a = 1) ∧
      (∀ a, C₀.rat A₀ a → Δ a = 1) ∧
      (∀ v x, Δ (RestrictedProduct.mulSingle C₀.K v x) = δ v x) ∧
      ∀ v t, unif (V v) t → ∀ x e, SatakeSection.Upper t A.w A.h x e →
        δ v x = EisSat.Q v ^ (-(∑ d ∈ pos A.D A.h \ pos A₀.D A.h, pairing d.1 e)) := by
  let _ : CharP F p := CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F)
    p (Fact.out : p.Prime).ne_zero
  let k' := ZMod p
  let _ : Algebra k' F := Algebra.compHom F (algebraMap k' (RatFunc k'))
  let _ : IsScalarTower k' (RatFunc k') F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : Infinite (RatFunc k') := Infinite.of_injective _ (RatFunc.algebraMap_injective k')
  let _ : Infinite F := Infinite.of_injective _ (algebraMap (RatFunc k') F).injective
  obtain ⟨a,ha',hf,hs⟩ := Parameter.coordinate k' F
  obtain ⟨v₀⟩ := Parameter.exists_place_of_coordinate k' F a ha' hf hs
  have := AlgebraicCurve.isCurveOver_of_transcendental ha' hf hs
  obtain ⟨N,hN,z,hz⟩ := gram_sum ha.modelG (out A.D c) (Finset.filter_subset _ _)
  let w := grade A₀.w z
  have hcen : ∀ d ∈ A₀.D, pairing d.1 z = 0 := by
    intro d hm
    rw [hd,Finset.mem_filter] at hm
    exact grade_central (c := c) ha.modelG hz d hm.1 hm.2
  have hfix : A₀.fixed z := by
    unfold Data.fixed
    rw [hw,hσ]
    exact fun g => grade_fixed (c := c) ha.modelG hz (A.σ g) (ha.stable g).2.1 (hc g)
  have s : Degree.Blocks w C₀.K (C₀.rat A₀) := by
    refine ⟨?_,local_bd ha₀ hv₀ hcen hfix,fun b _ h => adele_bd ha₀ hv₀ hcen hfix b h,
      hv₀.level,GroupModel.compact_localIntegers k'⟩
    intro v x
    exact USieg.central_entries ha₀.equations ha₀.modelG z hcen (TMA.coeV (V v))
      (((hv₀.subgroup v) _).mp x.property).1
  obtain ⟨z₀,hz₀,hz₀'⟩ := root_choice p hN
  let hv := hv₀.comap
  refine ⟨fun v => factor z₀ hz₀ _ (Degree.charge_mul k' hv s v),
    factor z₀ hz₀ _ (Degree.weight_mul k' hv s),?_,?_,?_,?_,?_⟩
  · intro v x hx
    change z₀ ^ (-charge k' hv w v x) = 1
    rw [Degree.charge_unit k' hv s v x hx,neg_zero,zpow_zero]
  · intro x hx
    change z₀ ^ (-EisMod.weight k' hv w x) = 1
    rw [Degree.weight_unit k' hv s x hx,neg_zero,zpow_zero]
  · intro x hx
    change z₀ ^ (-EisMod.weight k' hv w x) = 1
    rw [Degree.weight_rat k' hv s v₀ x hx,neg_zero,zpow_zero]
  · intro v x
    change z₀ ^ (-EisMod.weight k' hv w (RestrictedProduct.mulSingle C₀.K v x)) =
      z₀ ^ (-charge k' hv w v x)
    rw [Degree.weight_single k' hv s]
  intro v t ht x e hx
  change z₀ ^ (-charge k' hv w v x) = _
  have h₀ : (∑ i, grade A.w e i * w i) =
      N * ∑ d ∈ pos A.D A.h \ pos A₀.D A.h, pairing d.1 e := by
    unfold w
    rw [hw,hd,pos,pos,←out_eq ha.modelG ha.regular hdom]
    exact hz e
  rw [Degree.charge_upper k' hv s v ht hx,h₀,scale p hz₀']

end
end DualSupport.DuSat
end

section
namespace DualSupport
noncomputable section
open ResearchSupport.Defs.Ramanujan SatakeData SatakeSection Filter Topology
open scoped Classical
variable {F k : Type} [Field F] [Field k] {n r : ℕ}
    {V : Place F → ValuationSubring (TMA.B F)}
variable {A : Data F n r} {C : Sites V n}
    {u : Fin n → Lattice r} {τ : W F n} {L : Subgroup (GM n k)}
open TMA

open DuSat
variable {A₀ : Data F n r} {C₀ : Sites V n}
    {c : Lattice r} {a : A.G} {v : Place F}
    {U : Set (Place F)} {ι : k ≃+* ℂ}
    {B₀ : Place F → Subalgebra ℂ (Z k r → ℂ)} {z : Place F → Z k r} {g : C.Ad → ℂ}
    {L₀ : Subgroup (GM n k)}

structure Levi (A A₀ : Data F n r) (c : Lattice r) (a : A.G) : Prop where
  sep : DualSupport.sep a.val.val
  fixed : A.fixed c
  dominant : Cartan.Dominant A.D A.h c
  equations : A₀.S = EisMod.blockEqs A.S (grade A.w c)
  weights : A₀.w = A.w
  height : A₀.h = A.h
  perm : A₀.σ = A.σ
  roots : A₀.D = A.D.filter (fun d => pairing d.1 c = 0)
  rational : ∀ x, A₀.ds x ↔ A.ds (iso a.val x)

def rel (C : Sites V n) (A : Data F n r) (a : A.G)
    (v : Place F) (j : GM n (E (V v))) : GM n (E (V v)) := C.frame A a v * j⁻¹

structure ChartPair (A A₀ : Data F n r) (C C₀ : Sites V n) (a : A.G)
    (c : Lattice r) (U : Set (Place F)) : Prop where
  left : Valid A C
  right : Valid A₀ C₀
  pair : Levi A A₀ c a
  relative : ∀ v ∈ U, rel C A a v (C₀.j v) ∈ C.H v
  quasi : ∀ v ∈ U, A₀.qs (V v) (C₀.j v)
  cut : ∀ v ∈ U, EisSat.Cut (C.H v) (C₀.H v) (grade A.w c)

namespace Levi

lemma local_eq (h : Levi A A₀ c a) (W : ValuationSubring (B F)) :
    localSet A₀.σ (fun g => (A₀.d g).val) W =
    closure (source (InnerRad.delta A a) A.σ (coeV W)) := by
  rw [localSet_eq]
  congr 1
  ext x
  unfold source
  change (∃ y, _ ∧ _) ↔ ∃ y, _ ∧ _
  apply exists_congr
  intro y
  rw [←A₀.ds_iff,h.rational,InnerRad.delta_fix h.sep]

theorem conjugate (h : Levi A A₀ c a) (hp : Pinned A u τ L) (hc : Valid A C)
    (v : Place F) {j : GM n (E (V v))} (hj : ICv.good A₀.S j)
    (x : GM n (E (V v))) (hx : ICv.good A₀.S x) :
    MulAut.conj (rel C A a v j) x ∈ C.H v ↔
      j.inv * x.val * j.val ∈ localSet A₀.σ (fun g => (A₀.d g).val) (V v) := by
  have ht := InnerRad.frame_good hp hc a v
  rw [h.equations,EisMod.blockEqs_iff] at hj hx
  have hr : ICv.good A.S (rel C A a v j) := by
    let := (coeV (V v)).toAlgebra
    exact ICv.div (coeV (V v)) A.S A.G hp.equations ht hj.1
  rw [hc.subgroup,MulAut.conj_apply,InnerRad.conj_good hp (coeV (V v)) hr,
    and_iff_right hx.1,h.local_eq,InnerRad.loc_delta h.sep,localSet_eq]
  let t := C.j v
  let b := ICv.mp (coeV (V v)) a.val
  have e : rel C A a v j * x * (rel C A a v j)⁻¹ = t * (b * (j⁻¹ * x * j) * b⁻¹) * t⁻¹ := by
    change (t*b*j⁻¹)*x*(t*b*j⁻¹)⁻¹ = _
    group
  rw [e]
  have e' : (C.j v).inv * (t * (b * (j⁻¹*x*j) * b⁻¹) * t⁻¹).val * (C.j v).val =
      iso b (j.inv * x.val * j.val) := InnerRad.uniso t⁻¹ _
  rw [e']

theorem qs (h : Levi A A₀ c a) (hp : Pinned A u τ L) (hc : Valid A C)
    {j : GM n (E (V v))} (hj : ICv.good A₀.S j) (hs : A.qs (V v) (C.j v))
    (ht : rel C A a v j ∈ C.H v) : A₀.qs (V v) j := by
  refine ⟨hj,fun x hx => ?_⟩
  rw [←h.conjugate hp hc v hj x hx,h.perm]
  have e : x ∈ C.H v ↔ x.val ∈ localSet A.σ (fun _ => 1) (V v) := by
    rw [h.equations,EisMod.blockEqs_iff] at hx
    rw [hc.subgroup,and_iff_right hx.1,hs.2 x hx.1]
  rw [←e,MulAut.conj_apply]
  constructor
  · intro h'
    simpa only [mul_assoc,inv_mul_cancel,inv_mul_cancel_left,mul_one] using
      (C.H v).mul_mem ((C.H v).inv_mem ht) ((C.H v).mul_mem h' ht)
  exact fun hy => (C.H v).mul_mem ((C.H v).mul_mem ht hy) ((C.H v).inv_mem ht)

lemma cut (h : Levi A A₀ c a) (hp : Pinned A u τ L) (hc : Valid A C)
    (hc₀ : Valid A₀ C₀) (hs : A.qs (V v) (C.j v)) (hs₀ : A₀.qs (V v) (C₀.j v)) :
    EisSat.Cut (C.H v) (C₀.H v) (grade A.w c) := by
  refine EisSat.makeCut hp.equations hp.modelG h.fixed (Sites.good_local hc v hs) ?_
  intro x
  rw [Sites.good_local hc₀ v hs₀,h.perm,h.equations,EisMod.blockEqs_iff]
  exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩

def Charts (A A₀ : Data F n r) (C : Sites V n) (a : A.G) (U : Set (Place F)) :=
  ∀ v ∈ U, ∃ x : C.H v, ∃ j : GM n (E (V v)), C.frame A a v = x.val * j ∧
    ICv.good A₀.S j ∧ (intPair (O (V v)) (C.frame A a v) → intPair (O (V v)) j)

set_option maxHeartbeats 1400000 in
lemma sites (p : ℕ) [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F]
    [FunctionField (ZMod p) F] (h : Levi A A₀ c a) (hp : Pinned A u τ L)
    (hp₀ : Pinned A₀ u τ L₀) (hc : Valid A C)
    (hU : Uᶜ.Finite) (hs : ∀ v ∈ U, A.qs (V v) (C.j v))
    (ch : Charts A A₀ C a U) : ∃ C₀, ChartPair A A₀ C C₀ a c U := by
  obtain ⟨D,hD,_⟩ := hp₀.charts p hc.comap
  have local_chart (v) : ∃ j : GM n (E (V v)),
      (ICv.good A₀.S j ∧ ((∃ t, A₀.qs (V v) t) → A₀.qs (V v) j)) ∧
      (v ∈ U → rel C A a v j ∈ C.H v ∧ A₀.qs (V v) j ∧
        (intPair (O (V v)) (C.frame A a v) → intPair (O (V v)) j)) := by
    by_cases hmem : v ∈ U
    · obtain ⟨x,j,hx,hj,hi⟩ := ch v hmem
      have ht : rel C A a v j ∈ C.H v := by
        rw [rel,hx,mul_inv_cancel_right]
        exact x.property
      have hq := h.qs hp hc hj (hs v hmem) ht
      exact ⟨j,⟨hj,fun _ => hq⟩,fun _ => ⟨ht,hq,hi⟩⟩
    exact ⟨D.j v,hD.chart _,fun h => (hmem h).elim⟩
  choose j hj h' using local_chart
  choose H hH _ _ _ using fun v => TMA.setup (fun g => (A₀.d g).val) A₀.σ v (V v) (hc.comap v)
    (ZMod p) (j v) A₀.S A₀.G hp₀.equations
  let C₀ : Sites V n := ⟨j,H,fun v => TMA.cut (H v) (O (V v))⟩
  have hv : Valid A₀ C₀ := by
    refine ⟨hc.comap,hj,?_,?_,?_⟩
    · have hu : ∀ᶠ v in cofinite, v ∈ U := hU
      filter_upwards [hu,InnerRad.frame_reg p hc a] with v hv hreg
      have hk := (h' v hv).2.2 hreg
      exact fun i k => ⟨hk.1 i k,hk.2 i k⟩
    · intro v x
      rw [localSet_eq]
      exact hH v x
    intro v x
    change intPair (O (V v)) x.val ↔ _
    exact ⟨fun hh i l => ⟨hh.1 i l,hh.2 i l⟩,
      fun hh => ⟨fun i l => (hh i l).1,fun i l => (hh i l).2⟩⟩
  exact ⟨C₀,hc,hv,h,fun v hu => (h' v hu).1,fun v hu => (h' v hu).2.1,
    fun v hu => h.cut hp hc hv (hs v hu) (h' v hu).2.1⟩

end Levi

end
end DualSupport
end

section
namespace DualSupport
noncomputable section
open ResearchSupport.Defs.Ramanujan SatakeData SatakeSection Filter Topology
open scoped Classical
variable {F k : Type} [Field F] [Field k] {n r : ℕ}
    {V : Place F → ValuationSubring (TMA.B F)}
variable {A : Data F n r} {C : Sites V n}
    {u : Fin n → Lattice r} {τ : W F n} {L : Subgroup (GM n k)}
open TMA

open DuSat
variable {A₀ : Data F n r} {C₀ : Sites V n}
    {c : Lattice r} {a : A.G} {v : Place F}
    {U : Set (Place F)} {ι : k ≃+* ℂ}
    {B₀ : Place F → Subalgebra ℂ (Z k r → ℂ)} {z : Place F → Z k r} {g : C.Ad → ℂ}
    {L₀ : Subgroup (GM n k)}

structure Embeds (C C₀ : Sites V n) (A : Data F n r) (a : A.G)
    (e : C₀.Ad →* C.Ad) (d : C.Ad) (U : Set (Place F)) : Prop where
  out : ∀ m v, (e m v).val = MulAut.conj (rel C A a v (C₀.j v)) (m v).val
  shift : ∀ v ∈ U, (d v).val = rel C A a v (C₀.j v)
  cont : Continuous e

namespace ChartPair

set_option maxHeartbeats 1300000 in
lemma embed (p : ℕ) [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F]
    [FunctionField (ZMod p) F] (hp : Pinned A u τ L) (h : ChartPair A A₀ C C₀ a c U) :
    ∃ e d, Embeds C C₀ A a e d U := by
  let t := fun v => rel C A a v (C₀.j v)
  let f := fun v => MulAut.conj (t v)
  have mem (v : Place F) (x : C₀.H v) : f v x.val ∈ C.H v := by
    obtain ⟨hx,hx'⟩ := (h.right.subgroup _ _).mp x.property
    exact (h.pair.conjugate hp h.left v (h.right.chart _).1 _ hx).mpr hx'
  have hr : ∀ᶠ v in cofinite, intPair (O (V v)) (t v) := by
    filter_upwards [InnerRad.frame_reg p h.left a,h.right.integral] with v hf hj
    exact ⟨rmul hf.1 (fun i k => (hj i k).2),rmul (fun i k => (hj i k).1) hf.2⟩
  let ρ := fun v (x : C₀.H v) => (⟨f v x.val,mem v x⟩ : C.H v)
  have fr : ∀ᶠ v in cofinite, Set.MapsTo (ρ v) (C₀.K v : Set (C₀.H v)) (C.K v : Set (C.H v)) := by
    filter_upwards [hr] with v ht
    intro x hx
    have hi := (h.right.level v x).mp hx
    have hf := InnerRad.pair_conj (O (V v)) ht
      (show intPair (O (V v)) x.val from ⟨fun i j => (hi i j).1,fun i j => (hi i j).2⟩)
    exact (h.left.level v _).mpr fun i j => ⟨hf.1 i j,hf.2 i j⟩
  let e : C₀.Ad →* C.Ad :=
    { toFun := RestrictedProduct.map ρ fr
      map_one' := RestrictedProduct.ext _ _ fun v => Subtype.ext (map_one (f v))
      map_mul' x y := RestrictedProduct.ext _ _ fun v => Subtype.ext (map_mul (f v) (x v).val (y v).val) }
  have fe (v) : Continuous (ρ v) :=
    (show Continuous (fun x : C₀.H v => f v x.val) from
      (continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  have he : Continuous e :=
    RestrictedProduct.mapAlong_continuous (fun v => ↥(C₀.H v)) (fun v => ↥(C.H v))
      (𝓕₁:=cofinite) (𝓕₂:=cofinite)
      (A₁:=fun v => (C₀.K v : Set (C₀.H v))) (A₂:=fun v => (C.K v : Set (C.H v)))
      id tendsto_id ρ fr fe
  let d := fun v => if hu : v ∈ U then (⟨t v,h.relative v hu⟩ : C.H v) else 1
  have hd : ∀ᶠ v in cofinite, d v ∈ C.K v := by
    filter_upwards [hr] with v h'
    dsimp only [d]
    split
    · exact (h.left.level v _).mpr fun i j => ⟨h'.1 i j,h'.2 i j⟩
    · exact (C.K v).one_mem
  refine ⟨e,⟨d,hd⟩,fun x v => rfl,fun v hv => ?_,he⟩
  change (d v).val = _
  rw [show d v = _ from dite_eq_left hv]

end ChartPair
namespace Embeds
variable {e : C₀.Ad →* C.Ad} {d : C.Ad}

lemma rat (h : Embeds C C₀ A a e d U) (hp : Levi A A₀ c a)
    {q : C₀.Ad} (hq : C₀.rat A₀ q) : C.rat A (e q) := by
  obtain ⟨y,hy,hq⟩ := hq
  refine ⟨_,(hp.rational _).mp hy,fun v => ?_⟩
  let j := C₀.j v
  let t := C.frame A a v
  have ey : (j⁻¹ * (q v).val * j).val = (coeV (V v)).mapMatrix y := by
    rw [Units.val_mul,Units.val_mul,hq]
    exact InnerRad.uniso j⁻¹ _
  have em : (e q v).val = t * (j⁻¹ * (q v).val * j) * t⁻¹ := by
    rw [h.out]
    change (t * j⁻¹) * (q v).val * (t * j⁻¹)⁻¹ = _
    group
  rw [em,Units.val_mul,Units.val_mul,ey,iso,map_mul,map_mul]
  let s := C.j v
  let b := ICv.mp (coeV (V v)) a.val
  change (s.val*b.val) * _ * (b.inv*s.inv) = s.val * (b.val * _ * b.inv) * s.inv
  simp only [Matrix.mul_assoc]

lemma radMatrix (h : Embeds C C₀ A a e d U) (m : C₀.Ad) (v : Place F) :
    C.radMatrix A a v (e m) = MulAut.conj (C₀.j v)⁻¹ (m v).val := by
  change MulAut.conj (C.frame A a v)⁻¹ (e m v).val = _
  rw [h.out,rel]
  simp only [MulAut.conj_apply]
  group

lemma shift_at (h : Embeds C C₀ A a e d U) (m : C₀.Ad) (hv : v ∈ U) :
    ((e m * d) v).val = (d v).val * (m v).val := by
  change (e m v).val * (d v).val = _
  rw [h.out,h.shift v hv,MulAut.conj_apply,inv_mul_cancel_right]

end Embeds

end
end DualSupport
end

section
namespace DuCT
noncomputable section
open LiuWeyl.WN EisSat TMA RadA
variable {D : Type} [Field D] {n : ℕ} {w : Fin n → ℤ}
    {x y : U (Fin n) D} {H H₀ : Subgroup (U (Fin n) D)}

lemma depth_conj (hy : High w 0 y.val) (hx : depth w 1 x) :
    depth w 1 (y*x*y⁻¹) := by
  have e : dif (y*x*y⁻¹) = y.val * dif x * y.inv := by
    change y.val * x.val * y.inv - 1 = y.val * (x.val - 1) * y.inv
    rw [mul_sub,sub_mul,mul_one,y.val_inv]
  change High w 1 (dif (y*x*y⁻¹))
  rw [e]
  exact High.mul (High.mul hy (show High w 1 (dif x) from hx)) (high_inv hy)

lemma depth_par (hc : Cut H H₀ w) (b : par H w) :
    depth w 1 (b.val.val * (EisSat.proj hc b).val⁻¹) := by
  let a := (EisSat.proj hc b).val
  have hy : High w 0 a.val := RPar.blk_high ((hc.mem_iff _).mp (EisSat.proj hc b).property).2
  have he : dif (b.val.val * a⁻¹) = (b.val.val.val - a.val) * a.inv := by
    rw [sub_mul,a.val_inv]
    rfl
  change High w 1 (dif (b.val.val * a⁻¹))
  rw [he]
  refine High.mul (a:=1) (b:=0) ?_ (high_inv hy)
  intro i j hij
  rw [Matrix.sub_apply,sub_eq_zero]
  change _ = if w i = w j then _ else _
  by_cases h : w i = w j
  · rw [ite_eq_left h]
  rw [ite_eq_right h]
  exact b.property _ _ (by omega)

end
end DuCT

namespace DualSupport
noncomputable section
open ResearchSupport.Defs.Ramanujan SatakeData SatakeSection Filter Topology
open scoped Classical
variable {F k : Type} [Field F] [Field k] {n r : ℕ}
    {V : Place F → ValuationSubring (TMA.B F)}
variable {A : Data F n r} {C : Sites V n}
    {u : Fin n → Lattice r} {τ : W F n} {L : Subgroup (GM n k)}
open TMA

open DuSat LiuWeyl.WN
variable {A₀ : Data F n r} {C₀ : Sites V n}
    {c : Lattice r} {a : A.G} {v : Place F}
    {U : Set (Place F)} {ι : k ≃+* ℂ}
    {B₀ : Place F → Subalgebra ℂ (Z k r → ℂ)} {z : Place F → Z k r} {g : C.Ad → ℂ}
    {L₀ : Subgroup (GM n k)}

namespace ChartPair

variable {e : C₀.Ad →* C.Ad} {d : C.Ad}
lemma jHigh (h : ChartPair A A₀ C C₀ a c U) (v : Place F) :
    High (grade A.w c) 0 (C₀.j v).val := by
  have hj := (h.right.chart v).1
  rw [h.pair.equations,EisMod.blockEqs_iff] at hj
  exact RPar.blk_high hj.2

lemma mHigh (h : ChartPair A A₀ C C₀ a c U) (v : Place F) (x : C₀.H v) :
    High (grade A.w c) 0 x.val.val := by
  have hx := ((h.right.subgroup _ _).mp x.property).1
  rw [h.pair.equations,EisMod.blockEqs_iff] at hx
  exact RPar.blk_high hx.2

lemma radHigh (h : ChartPair A A₀ C C₀ a c U) (he : Embeds C C₀ A a e d U)
    (m : C₀.Ad) (v : Place F) : High (grade A.w c) 0 (C.radMatrix A a v (e m)).val := by
  rw [he.radMatrix]
  exact High.mul (High.mul (EisSat.high_inv (h.jHigh v)) (h.mHigh v (m v))) (h.jHigh v)

lemma stable (h : ChartPair A A₀ C C₀ a c U) (he : Embeds C C₀ A a e d U)
    (m : C₀.Ad) : DuCT.Normalizes (C.radical A c a) (e m) := by
  intro y
  change C.rad A c a y ↔ C.rad A c a ((e m)⁻¹ * y * e m)
  rw [C.rad_iff_depth,C.rad_iff_depth]
  constructor
  · intro hy v
    rw [map_mul,map_mul,map_inv]
    have t := DuCT.depth_conj (y:=(C.radMatrix A a v (e m))⁻¹)
      (EisSat.high_inv (h.radHigh he m v)) (hy v)
    rwa [inv_inv] at t
  intro hy v
  have t := DuCT.depth_conj (h.radHigh he m v) (hy v)
  rw [map_mul,map_mul,map_inv] at t
  simpa only [←mul_assoc,mul_inv_cancel,one_mul,mul_inv_cancel_right] using t

lemma par_rad (h : ChartPair A A₀ C C₀ a c U) (he : Embeds C C₀ A a e d U)
    (hv : v ∈ U) (y : C.H v) (m : C₀.H v)
    (hd : RadA.depth (grade A.w c) 1 (y.val * m.val⁻¹)) :
    RadA.depth (grade A.w c) 1
      (MulAut.conj (C.frame A a v)⁻¹ ((d v).val * y.val * (m.val⁻¹ * (d v).val⁻¹))) := by
  have hy : High (grade A.w c) 0 ((C₀.j v)⁻¹).val := EisSat.high_inv (h.jHigh v)
  have t := DuCT.depth_conj hy hd
  rw [MulAut.conj_apply,he.shift v hv,rel]
  convert t using 1
  group

lemma relative_rad (h : ChartPair A A₀ C C₀ a c U) (he : Embeds C C₀ A a e d U)
    (y : C.Ad) (m : C₀.Ad)
    (hy : ∀ v ∈ U, RadA.depth (grade A.w c) 1 ((y v).val * (m v).val⁻¹))
    (ho : ∀ v ∉ U, y v = 1 ∧ m v = 1) :
    C.rad A c a (d * y * (e m * d)⁻¹) := by
  rw [C.rad_iff_depth]
  intro v
  change RadA.depth _ _ (MulAut.conj (C.frame A a v)⁻¹
    ((d v).val * (y v).val * ((e m*d) v).val⁻¹))
  by_cases hv : v ∈ U
  · rw [he.shift_at m hv,mul_inv_rev]
    exact h.par_rad he hv _ _ (hy v hv)
  change RadA.depth _ _ (MulAut.conj (C.frame A a v)⁻¹
    ((d v).val * (y v).val * ((e m v).val * (d v).val)⁻¹))
  rw [he.out,(ho v hv).1,(ho v hv).2,Subgroup.coe_one,Subgroup.coe_one,map_one,
    mul_one,one_mul,mul_inv_cancel,map_one]
  exact RadA.depth.one _ _

lemma compare (h : ChartPair A A₀ C C₀ a c U) (he : Embeds C C₀ A a e d U)
    (hg : Along C A c a ι U B₀ z g)
    (y : C.Ad) (m : C₀.Ad)
    (hy : ∀ v ∈ U, RadA.depth (grade A.w c) 1 ((y v).val * (m v).val⁻¹))
    (ho : ∀ v ∉ U, y v = 1 ∧ m v = 1) (m' : C₀.Ad) (t : C.Ad) :
    g (e m' * d * y * t) = g (e (m'*m) * d * t) := by
  have ha := h.relative_rad he y m hy ho
  have hr := (h.stable he m' (e m' * (d*y*(e m*d)⁻¹) * (e m')⁻¹)).mpr (by
    simpa only [inv_mul_cancel_left,inv_mul_cancel_right,←mul_assoc,inv_mul_cancel,one_mul]
      using! ha)
  rw [←hg.unip _ hr (e (m'*m)*d*t)]
  rw [map_mul]
  congr 1
  group

end ChartPair

end
end DualSupport
end

section
/- The constant term is compatible with all linear combinations of
spherical operators, including operators inherited through earlier Levis.
Each double coset is counted with the same multiplicity on the transform
side and on the action side. -/
namespace DualSupport.DuSat
noncomputable section
open SatakeSection (Reps)
open EisSat (KBi Push)
open scoped Classical
section
variable {G M V X : Type} [Group G] [Group M] [AddCommGroup V] [Module ℂ V]
    {K : Subgroup G} {J : Subgroup M}
    {s : G → M} {δ : M → ℂ} {R : Finset G} {b : G}
    {p P : G → X → ℂ} {p' P' : M → X → ℂ}

lemma weighted_zero (hs : Push K J s) (hr : Reps K b R)
    (hδ : KBi J δ) (F : M → V) (hf : Spherical.Stable J F)
    (hz : ∀ a, ∃ S, Reps J a S ∧ (∑ y∈S, F y) = 0) :
    (∑ y∈R, δ (s y) • F (s y)) = 0 := by
  rw [← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro l
  rw [map_sum]
  refine EisSat.sum_zero_of_levi hs hr (fun y => l (δ y • F y)) ?_ ?_
  · intro x k hk
    rw [(hδ x k hk).1,hf x k hk]
  intro a
  obtain ⟨S,hS,he⟩ := hz a
  refine ⟨S,hS,?_⟩
  rw [←map_sum]
  have h : (∑ y∈S, δ y • F y) = ∑ y∈S, δ a • F y :=
    Finset.sum_congr rfl (fun y hy => by rw [hδ.on_coset (hS.1 y hy)])
  rw [h,←Finset.smul_sum,he,smul_zero,map_zero]

lemma include_alg (h : Family K p P) (h' : Family J p' P') (hs : Push K J s)
    (hδ : KBi J δ) (hp : ∀ y, p y = δ (s y) • p' (s y)) :
    Algebra.adjoin ℂ (Set.range P) ≤ Algebra.adjoin ℂ (Set.range P') := by
  apply Algebra.adjoin_le
  rintro _ ⟨a,rfl⟩
  obtain ⟨R,hR⟩ := h.reps a
  let W := Submodule.span ℂ (Set.range P')
  have hw : W ≤ (Algebra.adjoin ℂ (Set.range P')).toSubmodule :=
    Submodule.span_le.mpr Algebra.subset_adjoin
  apply hw
  apply (Submodule.Quotient.mk_eq_zero W).mp
  rw [←W.mkQ_apply,←h.sum a R hR,map_sum]
  simp_rw [hp,map_smul]
  refine weighted_zero hs hR hδ (fun y => W.mkQ (p' y))
    (fun x k hk => congrArg W.mkQ (h'.stable x k hk)) ?_
  intro c
  obtain ⟨T,hT⟩ := h'.reps c
  refine ⟨T,hT,?_⟩
  rw [←map_sum,h'.sum c T hT,W.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (Set.mem_range_self c)

lemma transfer_sum (h : Family K p P) (h' : Family J p' P') (hs : Push K J s)
    (hδ : KBi J δ) (hp : ∀ y, p y = δ (s y) • p' (s y))
    (F : M → V) (hf : Spherical.Stable J F)
    {L : (X → ℂ) →ₗ[ℂ] V} (hL : ∀ a R, Reps J a R → L (P' a) = ∑ y∈R, F y)
    (hR : Reps K b R) : L (P b) = ∑ y∈R, δ (s y) • F (s y) := by
  let D := fun y => L (p' y) - F y
  have hd : Spherical.Stable J D :=
    fun x k hk => by simp only [D,h'.stable x k hk,hf x k hk]
  have hz (c : M) : ∃ S, Reps J c S ∧ (∑ y∈S, D y) = 0 := by
    obtain ⟨S,hS⟩ := h'.reps c
    refine ⟨S,hS,?_⟩
    simp only [D,Finset.sum_sub_distrib,←map_sum,h'.sum c S hS,hL c S hS,sub_self]
  have he := weighted_zero hs hR hδ D hd hz
  simp only [D,smul_sub,Finset.sum_sub_distrib,sub_eq_zero] at he
  rw [←h.sum b R hR,map_sum]
  simp_rw [hp,map_smul]
  exact he

end
end
end DualSupport.DuSat
end

section
namespace DualSupport
noncomputable section
open ResearchSupport.Defs.Ramanujan SatakeData RestrictedProduct
open SatakeSection (Reps Upper)
open EisSat (Cut par proj inc KBi)
open scoped Classical
open DuSat
variable {F k : Type} [Field F] [Field k] {n r : ℕ}
    {V : Place F → ValuationSubring (TMA.B F)}
    {u : Fin n → Lattice r} {τ : W F n} {L L₀ : Subgroup (GM n k)}
    {A A₀ : Data F n r} {C C₀ : Sites V n} {ι : k ≃+* ℂ} {v : Place F}
    {B : Subalgebra ℂ (Z k r → ℂ)} {z : Z k r}
    {f : C.Ad → ℂ} {f₀ : C₀.Ad → ℂ} {c : Lattice r}

namespace DuSat

lemma tr_one {G : Type} [Group G] (f : G → ℂ) : tr 1 f = f :=
  funext fun m => congrArg f (mul_one m)

def sample (s : C₀.Ad → C.Ad) (x : C.Ad) (Δ : C₀.Ad → ℂ) :
    (C.Ad → ℂ) →ₗ[ℂ] (C₀.Ad → ℂ) where
  toFun f m := (Δ m)⁻¹ * f (s m * x)
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' a _ := funext fun _ => mul_left_comm _ a _

set_option maxHeartbeats 1200000 in
lemma lift_sample (h : SphAt A C ι v B z f)
    (hc : Cut (C.H v) (C₀.H v) (grade A.w c))
    (δ : C₀.H v →* ℂ) (x : C.Ad) (hx : x v = 1)
    (s : C₀.Ad → C.Ad) (Δ : C₀.Ad → ℂ) (hΔ : ∀ m, Δ m ≠ 0)
    (he : ∀ m : C₀.Ad, ∀ b : par (C.H v) (grade A.w c),
      f (s m * mulSingle C.K v b.val * x) =
        Δ m * δ (proj hc b) * f₀ (m * mulSingle C₀.K v (proj hc b)))
    (p : par (C.H v) (grade A.w c)) (a : C.H v) (ha : a ∈ C.K v) :
    sample s x Δ (tr (mulSingle C.K v (p.val * a)) f) =
      δ (proj hc p) • tr (mulSingle C₀.K v (proj hc p)) f₀ := by
  rw [mulSingle_mul,←right_mul,h.fixed a ha]
  have hcom : x * mulSingle C.K v p.val = mulSingle C.K v p.val * x := by
    ext w
    by_cases hw : w = v
    · subst w; simp [hx]
    simp [mulSingle_eq_of_ne _ _ hw]
  funext m
  change (Δ m)⁻¹ * f (s m * x * mulSingle C.K v p.val) =
    δ (proj hc p) * f₀ (m * mulSingle C₀.K v (proj hc p))
  rw [mul_assoc,hcom,←mul_assoc,he m p,←mul_assoc,←mul_assoc,inv_mul_cancel₀ (hΔ m),one_mul]

lemma lift_value (h : At A C ι v) (h₀ : At A₀ C₀ ι v)
    (hw : A₀.w = A.w) (hh : A₀.h = A.h) (hd : A₀.D ⊆ A.D)
    (hc : Cut (C.H v) (C₀.H v) (grade A.w c))
    (δ : C₀.H v →* ℂ)
    (hδe : ∀ t, unif (V v) t → ∀ b e, Upper t A.w A.h b e →
      δ b = EisSat.Q v ^ (-(∑ d ∈ pos A.D A.h \ pos A₀.D A.h, pairing d.1 e)))
    (p : par (C.H v) (grade A.w c)) {e} (he : Upper (uniformizer (V v)) A.w A.h p.val e)
    (a : C.H v) (ha : a ∈ C.K v) :
    value A C ι v (p.val*a) = δ (proj hc p) • value A₀ C₀ ι v (proj hc p) := by
  funext z
  have hle := EisSat.proj_upper hc he
  have hnorm := h₀.norm z
  unfold normalized at hnorm
  rw [hw,hh] at hnorm
  have hv := hnorm _ _ hle 1 (C₀.K v).one_mem
  rw [mul_one] at hv
  have hv' := h.norm z p.val e he a ha
  dsimp only at hv hv'
  rw [Pi.smul_apply,smul_eq_mul,hv',hv,hδe _ h.uniform _ e hle]
  exact EisSat.weight_split ι z h.Q (Finset.filter_subset_filter _ hd) e

end DuSat

set_option maxHeartbeats 1600000 in
theorem SphAt.descend (h : SphAt A C ι v B z f)
    (p : ℕ) [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    [IsAlgClosed k] (ha : Pinned A u τ L) (hv : Valid A C)
    (ha₀ : Pinned A₀ u τ L₀) (hv₀ : Valid A₀ C₀) (hqs : A₀.qs (V v) (C₀.j v))
    (hw : A₀.w = A.w) (hh : A₀.h = A.h) (hσ : A₀.σ = A.σ) (hd : A₀.D ⊆ A.D)
    (hdom : Cartan.Dominant A.D A.h c)
    (hc : Cut (C.H v) (C₀.H v) (grade A.w c))
    (δ : C₀.H v →* ℂ) (hδ : ∀ a ∈ C₀.K v, δ a = 1)
    (hδe : ∀ t, unif (V v) t → ∀ b e, Upper t A.w A.h b e →
      δ b = EisSat.Q v ^ (-(∑ d ∈ pos A.D A.h \ pos A₀.D A.h, pairing d.1 e)))
    (x : C.Ad) (hx : x v = 1)
    (s : C₀.Ad → C.Ad) (Δ : C₀.Ad → ℂ) (hΔ : ∀ m, Δ m ≠ 0)
    (he : ∀ m : C₀.Ad, ∀ b : par (C.H v) (grade A.w c),
      f (s m * mulSingle C.K v b.val * x) =
        Δ m * δ (proj hc b) * f₀ (m * mulSingle C₀.K v (proj hc b))) :
    SphAt A₀ C₀ ι v B z f₀ := by
  have hi : ∀ g ∈ (V v).inertiaSubgroup F, A₀.σ g.val = 1 := by rw [hσ]; exact h.inertia
  have hs := at_of p ι ha hv h.qs h.inertia
  have hs₀ := at_of p ι ha₀ hv₀ hqs hi
  have sample' := lift_sample h hc δ x hx s Δ hΔ he
  have hfc : sample s x Δ f = f₀ := by
    have hh := sample' 1 1 (C.K v).one_mem
    rw [mul_one,Subgroup.coe_one,map_one,map_one,one_smul,mulSingle_one,mulSingle_one] at hh
    rw [DuSat.tr_one,DuSat.tr_one] at hh
    exact hh
  have hfix : ∀ b ∈ C₀.K v, tr (mulSingle C₀.K v b) f₀ = f₀ := by
    intro b hb
    have hh := sample' (inc hc b) 1 (C.K v).one_mem
    rw [mul_one,h.fixed _ (EisSat.inc_mem hc (hv.level v) (hv₀.level v) b hb),
      EisSat.proj_inc,hδ b hb,one_smul,hfc] at hh
    exact hh.symm
  have pick (y : C.H v) :
      ∃ b : par (C.H v) (grade A.w c), ∃ a ∈ C.K v, y=b.val*a ∧
        ∃ e, Upper (uniformizer (V v)) A.w A.h b.val e := by
    obtain ⟨b,e,hb,a,ha',hy⟩ := hs.decomp y
    have hm := EisSat.upper_mem ha.equations ha.modelG ha.regular hdom (TMA.coeV (V v))
      (((hv.subgroup v) _).mp b.property).1 hb
    exact ⟨⟨b,hm⟩,a,ha',hy,e,hb⟩
  choose P a ka hy he' using pick
  let m := fun y => proj hc (P y)
  have hm : EisSat.Push (C.K v) (C₀.K v) m := by
    refine EisSat.push_proj (proj hc) (inc hc) (EisSat.proj_mem hc (hv.level v) (hv₀.level v))
      (EisSat.inc_mem hc (hv.level v) (hv₀.level v)) (EisSat.proj_inc hc) ?_
    intro y
    rw [show (P y).val⁻¹*y = a y from (inv_mul_eq_iff_eq_mul).mpr (hy y)]
    exact ka y
  have hbi : KBi (C₀.K v) δ := by
    intro y k hk
    rw [map_mul,map_mul,hδ k hk,mul_one,one_mul]
    exact ⟨rfl,rfl⟩
  have hval (y : C.H v) : value A C ι v y = δ (m y) • value A₀ C₀ ι v (m y) := by
    obtain ⟨e,he⟩ := he' y
    exact (congrArg (value A C ι v) (hy y)).trans
      (lift_value hs hs₀ hw hh hd hc δ hδe (P y) he (a y) (ka y))
  have hsub : alg A C ι v ≤ alg A₀ C₀ ι v :=
    include_alg hs.family hs₀.family hm hbi hval
  have hint : ∀ e ∈ lat A₀ (V v), IsIntegral B (mon ι e) := by
    unfold lat
    rw [hw,hσ]
    exact h.integral
  obtain ⟨l,hl,hl'⟩ := h.eigen
  obtain ⟨L,hl₀⟩ := hs₀.family.interpolate (tr_stable hfix)
  refine ⟨hqs,hi,hfix,h.sub.trans hsub,hint,L,hl₀,fun w hw' => ?_⟩
  have hlin (b) : L (trans A C ι v b) = ((sample s x Δ).comp l) (trans A C ι v b) := by
    obtain ⟨R,hR⟩ := hs.family.reps b
    rw [transfer_sum hs.family hs₀.family hm hbi hval _ (tr_stable hfix) hl₀ hR,
      LinearMap.comp_apply,hl b R hR,op,map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    exact ((congrArg (fun u => sample s x Δ (tr (mulSingle C.K v u) f)) (hy y)).trans
      (sample' (P y) (a y) (ka y))).symm
  rw [hs.family.linear_eq hlin (h.sub hw'),LinearMap.comp_apply,hl' w hw',map_smul,hfc]

end
end DualSupport
end

section
namespace DualSupport
noncomputable section
open ResearchSupport.Defs.Ramanujan SatakeData SatakeSection Filter Topology
open scoped Classical
variable {F k : Type} [Field F] [Field k] {n r : ℕ}
    {V : Place F → ValuationSubring (TMA.B F)}
variable {A : Data F n r} {C : Sites V n}
    {u : Fin n → Lattice r} {τ : W F n} {L : Subgroup (GM n k)}
open TMA

open DuSat RestrictedProduct
variable {A₀ : Data F n r} {C₀ : Sites V n}
    {c : Lattice r} {a : A.G} {v : Place F}
    {U : Set (Place F)} {ι : k ≃+* ℂ}
    {B₀ : Place F → Subalgebra ℂ (Z k r → ℂ)} {z : Place F → Z k r} {g : C.Ad → ℂ}
    {L₀ : Subgroup (GM n k)}

lemma Along.fixed_all (hg : Along C A c a ι U B₀ z g)
    (t : C.Ad) (ht : ∀ v, t v ∈ C.K v) (ho : ∀ v ∉ U, t v = 1) :
    tr t g = g := by
  let j := RestrictedProduct.structureMap (fun v => ↥(C.H v))
    (fun v => (C.K v : Set (C.H v))) cofinite
  have cj : Continuous j := RestrictedProduct.isEmbedding_structureMap.continuous
  let y : ∀ v, C.K v := fun v => ⟨t v,ht v⟩
  have h1 : (1 : ∀ v, C.K v) ∈ j ⁻¹' {s | tr s g = g} := DuSat.tr_one _
  obtain ⟨I,S,hS,hI⟩ := isOpen_pi_iff.mp ((hg.smooth.isOpen_fiber g).preimage cj) _ h1
  have tailfix (x : ∀ v, C.K v) (hx : ∀ v ∈ I, x v = 1) : tr (j x) g = g := by
    apply hI
    intro v hv
    rw [hx _ hv]
    exact (hS _ hv).2
  let good := fun (x : ∀ v, C.K v) => ∀ v ∉ U, x v = 1
  have step (D : Finset (Place F))
      (hd : ∀ x, good x → (∀ v ∈ D, x v = 1) → tr (j x) g = g) :
      ∀ x, good x → tr (j x) g = g := by
    induction D using Finset.induction_on with
    | empty => exact fun x hx => hd x hx (by simp)
    | @insert i D _ ih =>
      apply ih
      intro x hx he
      let t : ∀ v, C.K v := Pi.mulSingle i (x i)
      have eq : j (x*t⁻¹) * mulSingle C.K i (x i).val = j x := by
        apply RestrictedProduct.ext
        intro v
        change (x v).val * (t v).val⁻¹ * mulSingle C.K i (x i).val v = (x v).val
        by_cases hv : v = i
        · subst v
          simp [t]
        rw [mulSingle_eq_of_ne _ _ hv,show t v = 1 from Pi.mulSingle_eq_of_ne hv _]
        simp
      have fix : tr (mulSingle C.K i (x i).val) g = g := by
        by_cases hi : i ∈ U
        · exact (hg.sphere i hi).fixed _ (x i).property
        rw [hx i hi,Subgroup.coe_one,mulSingle_one,DuSat.tr_one]
      have zero (v) (hv : x v = 1 ∨ v = i) : (x*t⁻¹) v = 1 := by
        by_cases hv' : v=i
        · subst v
          simp [t]
        simp [t,Pi.mulSingle_eq_of_ne hv',hv.resolve_right hv']
      rw [←eq,←DuSat.right_mul,fix]
      exact hd _ (fun v hv => zero v (.inl (hx _ hv))) fun v hv =>
        zero v ((Finset.mem_insert.mp hv).imp_right (he v) |>.symm)
  exact step I (fun x _ => tailfix x) y (fun v hv => Subtype.ext (ho _ hv))

namespace ChartPair

set_option maxHeartbeats 1200000 in
lemma split_place (p : ℕ) [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F]
    [FunctionField (ZMod p) F] [IsAlgClosed k] (h : ChartPair A A₀ C C₀ a c U) (hp : Pinned A u τ L)
    (hg : Along C A c a ι U B₀ z g) (v) (x : C.H v) :
    ∃ (y : C.H v) (m : C₀.H v) (k : C.H v) (r : C.H v),
      x = y*r*k ∧ k ∈ C.K v ∧
      (x ∈ C.K v → y ∈ C.K v ∧ m ∈ C₀.K v ∧ r ∈ C.K v) ∧
      (v ∈ U → RadA.depth (grade A.w c) 1 (y.val * m.val⁻¹) ∧ r = 1) ∧
      (v ∉ U → y = 1 ∧ m = 1 ∧ k = 1) := by
  by_cases hv : v ∈ U
  · have hs := hg.sphere v hv
    have hs' := at_of p ι hp h.left hs.qs hs.inertia
    obtain ⟨b,l,hb,x',hk,ex⟩ := hs'.decomp x
    have hm := EisSat.upper_mem hp.equations hp.modelG hp.regular h.pair.dominant (coeV (V v))
      (((h.left.subgroup v) _).mp b.property).1 hb
    let q : EisSat.par (C.H v) (grade A.w c) := ⟨b,hm⟩
    refine ⟨b,EisSat.proj (h.cut v hv) q,x',1,by rw [mul_one,ex],hk,?_,
      fun _ => ⟨DuCT.depth_par _ q,rfl⟩,fun hn => (hn hv).elim⟩
    intro hx
    have hh : b ∈ C.K v := by
      rw [eq_mul_inv_of_mul_eq ex.symm]
      exact (C.K v).mul_mem hx ((C.K v).inv_mem hk)
    exact ⟨hh,EisSat.proj_mem _ (h.left.level v) (h.right.level v) q hh,(C.K v).one_mem⟩
  exact ⟨1,1,1,x,by simp,(C.K v).one_mem,fun hx => ⟨(C.K v).one_mem,(C₀.K v).one_mem,hx⟩,
    fun v' => (hv v').elim,fun _ => ⟨rfl,rfl,rfl⟩⟩

variable {e : C₀.Ad →* C.Ad} {d : C.Ad}

set_option maxHeartbeats 1400000 in
lemma nonzero (p : ℕ) [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F]
    [FunctionField (ZMod p) F] [IsAlgClosed k] (h : ChartPair A A₀ C C₀ a c U) (hp : Pinned A u τ L)
    (he : Embeds C C₀ A a e d U) (hg : Along C A c a ι U B₀ z g) :
    ∃ t : C.Ad, (∀ v ∈ U, t v = 1) ∧ ∃ m : C₀.Ad, g (e m * d * t) ≠ 0 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hg.nonzero
  let u := d⁻¹ * x
  choose y m k t hmul hk hi hU ho using fun v => h.split_place p hp hg v (u v)
  let a₁ : C.Ad := ⟨y,u.property.mono (fun v hv => (hi v hv).1)⟩
  let m₁ : C₀.Ad := ⟨m,u.property.mono (fun v hv => (hi v hv).2.1)⟩
  let k₁ : C.Ad := ⟨k,Eventually.of_forall hk⟩
  let t₁ : C.Ad := ⟨t,u.property.mono (fun v hv => (hi v hv).2.2)⟩
  have e1 : u = a₁*t₁*k₁ := RestrictedProduct.ext _ _ hmul
  have ex : x = (d*a₁*t₁)*k₁ := by rw [mul_assoc d,mul_assoc d,←e1];exact (mul_inv_cancel_left _ _).symm
  have ht := hg.fixed_all k₁ hk (fun v hv => (ho v hv).2.2)
  have eq := h.compare he hg a₁ m₁ (fun v hv => (hU v hv).1)
    (fun v hv => ⟨(ho v hv).1,(ho v hv).2.1⟩) 1 t₁
  rw [map_one,one_mul,one_mul] at eq
  refine ⟨t₁,fun v hv => (hU v hv).2,m₁,?_⟩
  rw [←eq,←congrFun ht (d*a₁*t₁)]
  change g (d*a₁*t₁*k₁) ≠ 0
  rw [←ex]
  exact hx

end ChartPair

end
end DualSupport
end

section
namespace DualSupport
noncomputable section
open ResearchSupport.Defs.Ramanujan SatakeData SatakeSection Filter Topology
open scoped Classical
variable {F k : Type} [Field F] [Field k] {n r : ℕ}
    {V : Place F → ValuationSubring (TMA.B F)}
variable {A : Data F n r} {C : Sites V n}
    {u : Fin n → Lattice r} {τ : W F n} {L : Subgroup (GM n k)}
open TMA

open DuSat RestrictedProduct
variable {A₀ : Data F n r} {C₀ : Sites V n}
    {c : Lattice r} {a : A.G} {v : Place F}
    {U : Set (Place F)} {ι : k ≃+* ℂ}
    {B₀ : Place F → Subalgebra ℂ (Z k r → ℂ)} {z : Place F → Z k r} {g : C.Ad → ℂ}
    {L₀ : Subgroup (GM n k)}

lemma locally_modulus (Δ : C₀.Ad →* ℂ) (ho : ∀ v, IsOpen (C₀.K v : Set (C₀.H v)))
    (hbox : ∀ x : C₀.Ad, (∀ v, x v ∈ C₀.K v) → Δ x = 1) :
    IsLocallyConstant (fun m => Δ m) := by
  let _ : Fact (∀ v, IsOpen (C₀.K v : Set (C₀.H v))) := ⟨ho⟩
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro x
  have hc : Continuous (fun y : C₀.Ad => x⁻¹ * y) := continuous_const.mul continuous_id
  refine ⟨_,(isOpen_forall_mem ho).preimage hc,?_,?_⟩
  · change ∀ v, (x⁻¹*x) v ∈ C₀.K v
    rw [inv_mul_cancel]
    exact fun v => (C₀.K v).one_mem
  · intro y hy
    have ht := congrArg (fun t => Δ x * t) (hbox (x⁻¹*y) hy)
    simpa only [← map_mul,mul_inv_cancel_left,mul_one] using ht

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
theorem ChartPair.transfer (p : ℕ) [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F]
    [FunctionField (ZMod p) F] [IsAlgClosed k] (h : ChartPair A A₀ C C₀ a c U)
    (hp : Pinned A u τ L) (hp₀ : Pinned A₀ u τ L₀) (hg : Along C A c a ι U B₀ z g) :
    ∃ f : C₀.Ad → ℂ, Active A₀ C₀ ι U B₀ z f := by
  obtain ⟨e,d,he⟩ := h.embed p hp
  obtain ⟨t,ht,m₀,hm₀⟩ := h.nonzero p hp he hg
  obtain ⟨δ,Δ,hδ,hbox,hrat,hs,hδe⟩ := DuSat.modulus p hp hp₀ h.right h.pair.weights
    h.pair.perm h.pair.fixed h.pair.dominant h.pair.roots
  have nz (x : C₀.Ad) : Δ x ≠ 0 := ((Group.isUnit x).map Δ).ne_zero
  let f := fun m : C₀.Ad => (Δ m)⁻¹ * g (e m*d*t)
  refine ⟨f,?_,?_,?_,?_⟩
  · exact fun h0 => mul_ne_zero (inv_ne_zero (nz m₀)) hm₀ (congrFun h0 m₀)
  · intro q hq m
    dsimp only [f]
    rw [map_mul,map_mul,hrat _ hq,one_mul,mul_assoc (e q),mul_assoc (e q),
      hg.fixed _ (he.rat h.pair hq) (h.stable he q)]
  · let _ : Fact (∀ v, IsOpen (C.K v : Set (C.H v))) := ⟨fun v => (h.left.topology p hp v).2.1⟩
    have hloc := locally_modulus (C₀:=C₀) Δ (fun v => (h.right.topology p hp₀ v).2.1) hbox
    have hc : Continuous (fun x : C₀.Ad => e x * (d*t)) := he.cont.mul continuous_const
    have hg' := hg.smooth.comp_continuous hc
    have hr := hloc.comp₂ hg' (fun (x : ℂ) (w : C.Ad → ℂ) (m : C₀.Ad) => (Δ m*x)⁻¹ * w (e m))
    change IsLocallyConstant (fun a : C₀.Ad => fun m : C₀.Ad => f (m*a))
    simpa only [f,tr,Function.comp_def,map_mul,mul_assoc] using hr
  · intro v hv
    refine (hg.sphere v hv).descend p hp h.left hp₀ h.right (h.quasi v hv)
      h.pair.weights h.pair.height h.pair.perm (by rw [h.pair.roots]; exact Finset.filter_subset _ _)
      h.pair.dominant (h.cut v hv) (δ v) (hδ v) (hδe v) t (ht v hv) (fun m => e m*d) Δ nz ?_
    intro m' b
    let y := mulSingle C.K v b.val
    let l := EisSat.proj (h.cut v hv) b
    let m := mulSingle C₀.K v l
    have hy : ∀ w ∈ U, RadA.depth (grade A.w c) 1 ((y w).val * (m w).val⁻¹) := by
      intro w _
      by_cases hw : w = v
      · subst w
        dsimp only [y,m]
        rw [mulSingle_eq_same,mulSingle_eq_same]
        exact DuCT.depth_par _ b
      · dsimp only [y,m]
        rw [mulSingle_eq_of_ne _ _ hw,mulSingle_eq_of_ne _ _ hw,
          Subgroup.coe_one,Subgroup.coe_one,inv_one,mul_one]
        exact RadA.depth.one _ _
    have ho : ∀ w ∉ U, y w = 1 ∧ m w = 1 := by
      intro w hw
      have hn : w ≠ v := fun e => hw (e.symm ▸ hv)
      exact ⟨mulSingle_eq_of_ne _ _ hn,mulSingle_eq_of_ne _ _ hn⟩
    change g (e m' * d * y * t) = Δ m' * δ v l * f (m'*m)
    rw [h.compare he hg y m hy ho m' t,←hs v l]
    change _ = Δ m' * Δ m * ((Δ (m'*m))⁻¹ * g (e (m'*m)*d*t))
    rw [←map_mul,←mul_assoc,mul_inv_cancel₀ (nz _),one_mul]

end
end DualSupport
end
