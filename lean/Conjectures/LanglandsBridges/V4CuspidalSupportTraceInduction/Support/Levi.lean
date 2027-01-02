import Mathlib
import Conjectures.LanglandsBridges.V4CuspidalSupportTraceInduction.Support.Satake
import Conjectures.LanglandsBridges.V4StandardLeviAutomorphicInduction.Height
import Conjectures.LanglandsBridges.V4StandardLeviAutomorphicInduction.SphericalSection
import Conjectures.LanglandsBridges.V4CuspidalSupportTraceInduction.Support.Radical
import Conjectures.LanglandsBridges.V4UnramifiedIntegralModelDescent
import Conjectures.LanglandsBridges.V4AdelicParabolicCompactRepresentatives
import Conjectures.LanglandsBridges.V4CuspidalSupportTraceInduction.Support.ConstantTerm

-- From wgyhm, Goldbach 5ab07982a0, Apache-2.0. Relocated support module for this proof.
/-!
Pass to a dominant cocharacter, construct the rational Levi and its local
charts, and verify the strict decrease of the root count.
-/

section
/- The matrix Levi model is adapted from the registered proof
Conjectures.LanglandsBridges.V4NonellipticWeilStandardLevi, NEl.levi_model
and its supporting lemmas (lines 18–27 and 512–832). Its original upstream
declarations for InnerForms.block and RPar collide with the adelic modules.
Here the tangent space is the one from SatakeData.lie_of_pin, and the
block algebra is that of V4OnePlaceSiegelCover. -/
noncomputable section
namespace DualSupport.DuSat.Std
open SatakeData LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WC LiuWeyl.WN SatakeLeading
variable {k : Type} [Field k] {n r : ℕ} {G : Subgroup (LiuWeyl.WY.M k n)ˣ}
    {w : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}
    {v u : Fin n → ℤ} {x y : LiuWeyl.WY.M k n}
def leviGroup (L : Subgroup (LiuWeyl.WY.M k n)ˣ) (v : Fin n → ℤ) : Subgroup (LiuWeyl.WY.M k n)ˣ where
  carrier := {g | g∈L ∧ block v g.val}
  one_mem' := ⟨L.one_mem,fun i j h => Matrix.one_apply_ne (fun e => h (congrArg v e))⟩
  mul_mem' := fun hx hy => ⟨L.mul_mem hx.1 hy.1,RPar.blk_mul hx.2 hy.2⟩
  inv_mem' := by
    intro g hg
    refine ⟨L.inv_mem hg.1,?_⟩
    change block v g.inv
    rw [←Matrix.inv_eq_right_inv g.val_inv]
    exact RPar.blk_inv hg.2 g.isUnit

lemma pin_entry {a : Lattice r} (ht : pin G w a x) :
    ∃ i j, x i j ≠ 0 ∧ w i - w j = a := by
  by_contra! he
  apply ht.1
  ext i j
  exact by_contra fun hn => he i j hn (ht.2.1 i j hn)

set_option maxHeartbeats 800000 in
lemma lmats : mats (leviGroup G v) = RPar.blocks (mats G) v := by
  ext x
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact ⟨mats_mem hg.1,hg.2⟩
  · rintro ⟨⟨g,hg,rfl⟩,hb⟩
    exact ⟨g,⟨hg,hb⟩,rfl⟩

set_option maxHeartbeats 800000 in
lemma lray (_h : High v 0 x) {i j : Fin n} (he : v i = v j) : WC.ray v x 0 i j = x i j := by
  simp only [WC.ray,Matrix.of_apply,he,sub_self,Int.toNat_zero,pow_zero,mul_one]

set_option maxHeartbeats 800000 in
lemma lrayHigh (h : High v 0 x) (h' : High u 0 x) : High u 0 (WC.ray v x 0) := by
  intro i j hij
  by_cases he : v i = v j
  · rw [lray h he,h' i j hij]
  exact RPar.blk_ray h _ _ he

set_option maxHeartbeats 800000 in
lemma lmul (hx : High v 0 x) (hy : High v 0 y) : High v 0 (x*y) := by
  simpa only [zero_add] using hx.mul hy

set_option maxHeartbeats 800000 in
lemma lrayMul (hx : High v 0 x) (hy : High v 0 y) :
    WC.ray v (x*y) 0 = WC.ray v x 0 * WC.ray v y 0 := by
  ext i j
  by_cases he : v i = v j
  · rw [lray (lmul hx hy) he, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    rcases lt_trichotomy (v i) (v t) with h|h|h
    · rw [hx _ _ (sub_neg.mpr h),RPar.blk_ray hx i t h.ne,zero_mul,zero_mul]
    · rw [lray hx h,lray hy (h.symm.trans he)]
    rw [hy t j (by omega),RPar.blk_ray hy t j (by omega),mul_zero,mul_zero]
  exact (RPar.blk_ray (lmul hx hy) i j he).trans
    (RPar.blk_mul (RPar.blk_ray hx) (RPar.blk_ray hy) i j he).symm

set_option maxHeartbeats 800000 in
lemma diagBlk (h : diag x) : block v x := fun i j e => h i j (fun a => e (congrArg v a))

set_option maxHeartbeats 800000 in
lemma lpinLie [IsAlgClosed k] {a : Lattice r} (hx : pin G w a x) : lie (mats G) x :=
  SatakeData.lie_of_pin hx

set_option maxHeartbeats 800000 in
lemma lirred (hi : irred (mats G)) (f g : MvPolynomial (Bi n) k) (hf : vanish G (f*g)) :
    vanish G f ∨ vanish G g := by
  have hh := irred_rational hi (fun _ h => (group G).det h) (rat_eval f) (rat_eval g)
  have hem (p : MvPolynomial (Bi n) k) :
      vanish G p ↔ ∀ x ∈ mats G, MvPolynomial.eval (coord x x⁻¹) p = 0 := by
    constructor
    · rintro h _ ⟨x,hx,rfl⟩
      rw [Matrix.inv_eq_right_inv x.val_inv]
      exact h _ hx
    intro h x hx
    rw [←Matrix.inv_eq_right_inv x.val_inv]
    exact h _ (mats_mem hx)
  rw [hem,hem]
  apply hh
  intro x hx
  rw [←map_mul]
  exact (hem _).mp hf _ hx

set_option maxHeartbeats 800000 in
lemma lroot [IsAlgClosed k] (hG : model G w D) (c a : Lattice r) :
    root (leviGroup G (grade w c)) w a ↔ root G w a ∧ pairing a c = 0 := by
  constructor
  · rintro ⟨ha,x,hx⟩
    have hl := lpinLie hx
    rw [lmats] at hl
    obtain ⟨i,j,hne,he⟩ := pin_entry hx
    have hb : grade w c i = grade w c j := by
      by_contra hn
      exact hne (lie_zero_coord hl (fun g hg => hg.2 i j hn))
    refine ⟨⟨ha,x,hx.1,hx.2.1,fun f hf => hx.2.2 _ (fun g hg => hf _ hg.1)⟩,?_⟩
    rw [←he,pairing_sub]
    exact sub_eq_zero.mpr hb
  rintro ⟨⟨ha,x,hx⟩,he⟩
  refine ⟨ha,x,pin_of_lie ?_ hx.1 hx.2.1⟩
  rw [lmats]
  apply lie_levi (group G) hG.irreducible hG.isClosed (hG.grade_co c) (lpinLie hx)
  intro i j hn
  by_contra ht
  rw [←hx.2.1 i j ht,pairing_sub] at he
  exact hn (sub_eq_zero.mp he)

set_option maxHeartbeats 800000 in
lemma lclosed (hG : model G w D) (v : Fin n → ℤ) (g : (LiuWeyl.WY.M k n)ˣ)
    (h : ∀ f, vanish (leviGroup G v) f → MvPolynomial.eval (coord g.val g.inv) f = 0) :
    g ∈ leviGroup G v := by
  refine ⟨hG.2.1 _ (fun f hf => h _ (fun y hy => hf y hy.1)),?_⟩
  intro i j he
  have hh := h (MvPolynomial.X (true,i,j)) (fun y hy => by
    rw [MvPolynomial.eval_X]
    exact hy.2 i j he)
  rw [MvPolynomial.eval_X] at hh
  exact hh

set_option maxHeartbeats 800000 in
lemma lrefl [IsAlgClosed k] (hG : model G w D) (c a b : Lattice r) :
    (a,b) ∈ D.filter (fun d => pairing d.1 c = 0) ↔
      root (leviGroup G (grade w c)) w a ∧ pairing a b = 2 ∧
      ∃ g ∈ leviGroup G (grade w c), ∀ t : Fin r → kˣ, g.val * tor w t * g.inv =
        tor w (fun i => t i / chi t a ^ b i) := by
  rw [Finset.mem_filter, hG.2.2.2.2.2.2, lroot hG]
  constructor
  · rintro ⟨⟨hr,hp,g,hg,he⟩,hz⟩
    refine ⟨⟨hr,hz⟩,hp,g,⟨hg,?_⟩,he⟩
    apply WY.Cycle.block_pt.mpr
    intro z
    have e := he (fun j => z ^ c j)
    change pairing a c = 0 at hz
    simp only [chi_pow,hz,zpow_zero,one_zpow,div_one,tor_pow] at e
    change g.val * pt (grade w c) z = pt (grade w c) z * g.val
    calc
      _ = g.val * pt (grade w c) z * (g.inv * g.val) := by rw [g.inv_val,mul_one]
      _ = _ := by rw [←mul_assoc,e]
  rintro ⟨⟨hr,hz⟩,hp,g,hg,he⟩
  exact ⟨⟨hr,hp,g,hg.1,he⟩,hz⟩

set_option maxHeartbeats 800000 in
lemma lbruhat [IsAlgClosed k] (hG : model G w D) (hu : co (mats G) u)
    (hv : co (mats G) v) (hlt : ∀ i j, u i < u j → v i < v j) (a : leviGroup G u) :
    ∃ p q z : leviGroup G u, High v 0 p.val.val ∧ High v 0 q.val.val ∧
      normal (mats G) z.val.val ∧ a = p*z*q := by
  have h := group G
  obtain ⟨p,q,z,hp,hq,hpv,hqv,hz,he⟩ :=
    bruhat h hG.irreducible hG.isClosed hG.param hG.maximal hG.rank v hv _ (mats_mem a.property.1)
  have hpu : High u 0 p := fun i j hij => hpv i j (sub_neg.mpr (hlt i j (sub_neg.mp hij)))
  have hqu : High u 0 q := fun i j hij => hqv i j (sub_neg.mpr (hlt i j (sub_neg.mp hij)))
  have hzu : High u 0 z := by
    have hzu' := lmul (lmul (hpu.inv (h.group _ hp).1) (RPar.blk_high a.property.2))
      (hqu.inv (h.group _ hq).1)
    rw [he,←mul_assoc p⁻¹,Matrix.nonsing_inv_mul_cancel_left _ _ (h.det hp),
      Matrix.mul_nonsing_inv_cancel_right _ _ (h.det hq)] at hzu'
    exact hzu'
  have hzb := normal_hi_block h hu hz (hzu.minor_unit (h.group _ hz.1).1)
  have hep : WC.ray u p 0 ∈ mats (leviGroup G u) := by
    rw [lmats]
    exact ⟨ray_limit h hG.isClosed hu hp hpu,RPar.blk_ray hpu⟩
  have heq : WC.ray u q 0 ∈ mats (leviGroup G u) := by
    rw [lmats]
    exact ⟨ray_limit h hG.isClosed hu hq hqu,RPar.blk_ray hqu⟩
  have hez : z ∈ mats (leviGroup G u) := by rw [lmats]; exact ⟨hz.1,hzb⟩
  obtain ⟨p',hp',ep⟩ := hep
  obtain ⟨q',hq',eq⟩ := heq
  obtain ⟨z',hz',ez⟩ := hez
  refine ⟨⟨p',hp'⟩,⟨q',hq'⟩,⟨z',hz'⟩,?_,?_,?_,?_⟩
  · exact ep.symm ▸ lrayHigh hpu hpv
  · exact eq.symm ▸ lrayHigh hqu hqv
  · exact ez.symm ▸ hz
  apply Subtype.ext
  apply Units.ext
  change a.val.val = p'.val * z'.val * q'.val
  rw [ep,ez,eq,←RPar.ray_blk a.property.2,he,lrayMul (lmul hpu hzu) hqu,
    lrayMul hpu hzu,RPar.ray_blk hzb]

set_option maxHeartbeats 800000 in
lemma lupper [Infinite k] (hG : model G w D) (hv : General (mats G) v)
    (hx : x ∈ mats G) (ht : High v 0 x) : upper v x := by
  intro i j hij he
  rcases he.eq_or_lt with h|h
  · rw [←lray ht h]
    exact (ray_diag (group G) hG.isClosed hG.param hG.maximal hv.1 hv.2 hx ht).2 _ _ hij
  exact ht _ _ (sub_neg.mpr h)

set_option maxHeartbeats 800000 in
lemma lunip (hx : upper v x) (hn : (x-1)^n = 0) (i : Fin n) : x i i = 1 := by
  have hu : upper v (x-1) := fun a b hab h => by
    rw [Matrix.sub_apply,hx a b hab h, Matrix.one_apply_ne hab,sub_zero]
  have hp (m : ℕ) : upper v ((x-1)^m) ∧ ((x-1)^m) i i = (x i i - 1)^m := by
    induction m with
    | zero =>
      rw [pow_zero,pow_zero]
      exact ⟨fun a b hab _ => Matrix.one_apply_ne hab, Matrix.one_apply_eq _⟩
    | succ m ih =>
      rw [pow_succ,pow_succ]
      exact ⟨multiply_upper ih.1 hu,by rw [diag_mul_entry ih.1 hu,ih.2,Matrix.sub_apply,Matrix.one_apply_eq]⟩
  have e := (hp n).2
  rw [hn,Matrix.zero_apply] at e
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero e.symm)

set_option maxHeartbeats 800000 in
lemma linv {a : leviGroup G u} (hx : High v 0 a.val.val) : High v 0 (a⁻¹).val.val := by
  change High v 0 a.val.inv
  rw [← Matrix.inv_eq_right_inv a.val.val_inv]
  exact hx.inv a.val.isUnit

set_option maxHeartbeats 800000 in
lemma lnz [Infinite k] (hG : model G w D) (hv : General (mats G) v)
    {a : leviGroup G u} (hx : High v 0 a.val.val) (i : Fin n) : a.val.val i i ≠ 0 :=
  (diag_nz a.val (lupper hG hv (mats_mem a.property.1) hx)
    (lupper hG hv (mats_mem (a⁻¹).property.1) (linv (a:=a) hx)) i).1

set_option maxHeartbeats 800000 in
lemma ldiag [Infinite k] (hG : model G w D) (hv : General (mats G) v)
    {p q s t t' m : leviGroup G u} (hp : High v 0 p.val.val) (hq : High v 0 q.val.val)
    (ht : diag t.val.val) (ht' : diag t'.val.val)
    (hs : s = q⁻¹*t*q) (he : m*s*p = p*t') (hn : (m.val.val-1)^n = 0) :
    t'.val.val = t.val.val := by
  have ht0 : High v 0 t.val.val := RPar.blk_high (diagBlk ht)
  have ht1 : High v 0 t'.val.val := RPar.blk_high (diagBlk ht')
  have hs0 : High v 0 s.val.val := by
    rw [hs]
    exact lmul (lmul (linv (a:=q) hq) ht0) hq
  have hm : High v 0 m.val.val := by
    have he' : m = p*t'*(s*p)⁻¹ := by rw [← he]; group
    rw [he']
    exact lmul (lmul hp ht1) (linv (a:=s*p) (lmul hs0 hp))
  have hu (a : leviGroup G u) (ha : High v 0 a.val.val) :=
    lupper hG hv (mats_mem a.property.1) ha
  have e1 : m.val.val * s.val.val * p.val.val = p.val.val * t'.val.val :=
    congrArg (fun a : leviGroup G u => a.val.val) he
  have e2 : q.val.val * s.val.val = t.val.val * q.val.val :=
    congrArg (fun a : leviGroup G u => a.val.val) (show q*s=t*q by rw [hs]; group)
  ext i j
  by_cases hij : i = j
  · subst j
    have e := congrArg (fun x : LiuWeyl.WY.M k n => x i i) e1
    have f := congrArg (fun x : LiuWeyl.WY.M k n => x i i) e2
    rw [diag_mul_entry (multiply_upper (hu m hm) (hu s hs0)) (hu p hp),
      diag_mul_entry (hu m hm) (hu s hs0),diag_mul_entry (hu p hp) (hu t' ht1),
      lunip (hu m hm) hn,one_mul,mul_comm] at e
    rw [diag_mul_entry (hu q hq) (hu s hs0),diag_mul_entry (hu t ht0) (hu q hq),mul_comm] at f
    exact (mul_left_cancel₀ (lnz hG hv (a:=p) hp i) e.symm).trans
      (mul_right_cancel₀ (lnz hG hv (a:=q) hq i) f)
  rw [ht' i j hij,ht i j hij]

set_option maxHeartbeats 800000 in
lemma lupper_comm [IsAlgClosed k] (hG : model G w D) (hu : co (mats G) u)
    (hv : General (mats G) v) (hlt : ∀ i j, u i < u j → v i < v j)
    (a : leviGroup G u)
    (hn : ∀ s : leviGroup G u, ((a*s*a⁻¹*s⁻¹).val.val-1)^n = 0) :
    upper v a.val.val := by
  obtain ⟨p,q,z,hp,hq,hz,he⟩ := lbruhat hG hu hv.1 hlt a
  have hzd : diag z.val.val := by
    apply (show (∀ t, T (mats G) t → Commute z.val.val t) → diag z.val.val from
      fun h => (hG.maximal _ hz.1 h).2)
    rintro _ ⟨⟨t,ht,rfl⟩,hd⟩
    let t₀ : leviGroup G u := ⟨t,ht,diagBlk hd⟩
    let t' := z*t₀*z⁻¹
    let s := q⁻¹*t₀*q
    let m := a*s*a⁻¹*s⁻¹
    have ht' : diag t'.val.val := by
      change diag (z.val.val*t.val*z.val.inv)
      rw [←Matrix.inv_eq_right_inv z.val.val_inv]
      exact (hz.2.1 _ ⟨mats_mem ht,hd⟩).2
    have hem : m*s*p = p*t' := by
      dsimp only [m,s,t']
      rw [he]
      group
    have e := ldiag hG hv (p:=p) (q:=q) (s:=s) (t:=t₀) (t':=t') (m:=m)
      hp hq hd ht' rfl hem (hn s)
    change z.val.val*t.val*z.val.inv = t.val at e
    change z.val.val*t.val = t.val*z.val.val
    calc
      _ = z.val.val*t.val*(z.val.inv*z.val.val) := by rw [z.val.inv_val,mul_one]
      _ = _ := by rw [←mul_assoc,e]
  apply lupper hG hv (mats_mem a.property.1)
  rw [he]
  exact lmul (lmul hp (RPar.blk_high (diagBlk hzd))) hq

set_option maxHeartbeats 800000 in
lemma levi_neg : leviGroup G (-u) = leviGroup G u := by
  ext a
  change (a∈G ∧ block (-u) a.val) ↔ (a∈G ∧ block u a.val)
  simp only [block,Pi.neg_apply,ne_eq,neg_inj]

set_option maxHeartbeats 800000 in
lemma lred [IsAlgClosed k] (hG : model G w D) (hu : co (mats G) u)
    (N : Subgroup (leviGroup G u)) (hn : N.Normal)
    (hp : ∀ a ∈ N, (a.val.val-1)^n = 0) : N = ⊥ := by
  obtain ⟨v,hv,hlt⟩ := refine_order (group G) hu
  apply (Subgroup.eq_bot_iff_forall N).mpr
  intro a ha
  have hn' (s : leviGroup G u) : ((a*s*a⁻¹*s⁻¹).val.val-1)^n = 0 := by
    apply hp
    rw [mul_assoc a s, mul_assoc a]
    exact N.mul_mem ha (hn.conj_mem _ (N.inv_mem ha) s)
  have ht := lupper_comm hG hu hv hlt a hn'
  have hlt' : ∀ i j, (-u) i < (-u) j → (-v) i < (-v) j := by
    intro i j hij
    exact neg_lt_neg (hlt j i (neg_lt_neg_iff.mp hij))
  have h' := lupper_comm hG ((group G).co_neg hu) (general_neg (group G) hv) hlt'
  rw [levi_neg] at h'
  have ht' := h' a hn'
  apply Subtype.ext
  apply Units.ext
  change a.val.val = 1
  ext i j
  by_cases hij : i = j
  · subst j
    rw [lunip ht (hp a ha),Matrix.one_apply_eq]
  rw [Matrix.one_apply_ne hij]
  rcases le_total (v i) (v j) with h|h
  · exact ht i j hij h
  exact ht' i j hij (neg_le_neg h)

set_option maxHeartbeats 800000 in
lemma levi_model [IsAlgClosed k] (hG : model G w D) (c : Lattice r) :
    model (leviGroup G (grade w c)) w (D.filter fun d => pairing d.1 c = 0) := by
  refine ⟨lirred ?_,lclosed hG _,lred hG (hG.grade_co c),hG.2.2.2.1,?_,?_,lrefl hG c⟩
  · rw [lmats]
    exact RPar.irr_block (group G) hG.irreducible hG.isClosed (hG.grade_co c)
  · intro t
    obtain ⟨g,hg,e⟩ := hG.2.2.2.2.1 t
    exact ⟨g,⟨hg,e.symm ▸ diagBlk (tor_diag w t)⟩,e⟩
  exact fun g hg h => hG.2.2.2.2.2.1 g hg.1 h

end DualSupport.DuSat.Std
end
end

section
namespace DualSupport.DuSat
noncomputable section
open ResearchSupport.Defs.Ramanujan SatakeData SatakeData.Cartan
open LiuWeyl
open scoped Classical
variable {F k E : Type} [Field F] [Field k] [Field E] {n r : ℕ}
    {u : Fin n → Lattice r} {τ : W F n} {L : Subgroup (GM n k)}
    {A : Data F n r} {c : Lattice r} {a : A.G}

def rotated (A : Data F n r) (a : A.G) (g : TMA.G F) : GM n (TMA.B F) :=
  a.val⁻¹ * (A.d g).val * Units.map (RPar.ga A.σ g).toRingHom.toMonoidHom a.val

lemma rot_val (A : Data F n r) (a : A.G) (g : TMA.G F) :
    (rotated A a g).val = a.val.inv * (A.d g).val.val * RPar.ga A.σ g a.val.val := rfl

lemma rot_mem (hp : Pinned A u τ L) (a : A.G) (g : TMA.G F) :
    rotated A a g ∈ A.G := by
  have hf := USieg.make_frame hp.modelG ⟨A.S,hp.equations⟩ hp.openKer
    (fun g => (hp.stable g).2.1) hp.fixed
  obtain ⟨y,hy,he⟩ := hf.stable g _ (mats_mem a.property)
  have he' : y = Units.map (RPar.ga A.σ g).toRingHom.toMonoidHom a.val := Units.ext he
  exact A.G.mul_mem (A.G.mul_mem (A.G.inv_mem a.property) (A.d g).property) (he' ▸ hy)

lemma rot_tw (A : Data F n r) (a : A.G) (g : TMA.G F) (x : M n (TMA.B F)) :
    (rotated A a g).val * RPar.ga A.σ g x * (rotated A a g).inv =
    a.val.inv * A.tw g (a.val.val * x * a.val.inv) * a.val.val := by
  rw [Data.tw_eq]
  change a.val.inv * (A.d g).val.val * RPar.ga A.σ g a.val.val * RPar.ga A.σ g x *
    (RPar.ga A.σ g a.val.inv * ((A.d g).val.inv * a.val.val)) =
    a.val.inv * ((A.d g).val.val * RPar.ga A.σ g (a.val.val * x * a.val.inv) * (A.d g).val.inv) * a.val.val
  simp only [map_mul,mul_assoc]

lemma conj_cancel (a : GM n E) (x : M n E) :
    a.inv * (a.val*x*a.inv) * a.val = x := by
  rw [←mul_assoc,←mul_assoc,a.inv_val,one_mul,mul_assoc,a.inv_val,mul_one]

lemma sep_mul {x y : M n (TMA.B F)} (hx : sep x) (hy : sep y) : sep (x*y) := by
  have h : RPar.sep F x := fun i j => mem_separableClosure_iff.mpr (hx i j)
  have h' : RPar.sep F y := fun i j => mem_separableClosure_iff.mpr (hy i j)
  exact fun i j => mem_separableClosure_iff.mp (h.mul h' i j)

lemma sep_inv {a : GM n (TMA.B F)} (ha : sep a.val) : sep a.inv := by
  have h : RPar.sep F a.val := fun i j => mem_separableClosure_iff.mpr (ha i j)
  have hi := h.inv a.isUnit
  rw [Matrix.inv_eq_right_inv a.val_inv] at hi
  exact fun i j => mem_separableClosure_iff.mp (hi i j)

lemma rev_rel {x : GM n E} [Infinite E] {v e : Fin n → ℤ} (h : WN.Rel v e x.val) :
    WN.Rel e v x.inv := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp x.isUnit
  have hr := (USieg.aligns_of_rel h hu).rev hu
  rw [Matrix.inv_eq_right_inv x.val_inv] at hr
  exact hr.eqs ((Matrix.isUnit_iff_isUnit_det _).mp x⁻¹.isUnit)

def embedUnit (t : Fˣ) : (TMA.B F)ˣ :=
  Units.map (algebraMap F (TMA.B F)).toMonoidHom t

lemma ch_eq (A : Data F n r) (c : Lattice r) (a : A.G) (t : Fˣ) :
    A.ch c a t = a.val.val * WY.pt (grade A.w c) (embedUnit t) * a.val.inv := by
  unfold Data.ch WY.pt
  simp only [Units.val_zpow_eq_zpow_val]
  rfl

lemma ga_pt (σ : W F n) (g : TMA.G F) (e : Fin n → ℤ) (t : Fˣ) :
    RPar.ga σ g (WY.pt e (embedUnit t)) =
      WY.pt (e ∘ (σ g).symm) (embedUnit t) := by
  ext i j
  simp only [RPar.ga_apply,map_inv,WY.pt,Matrix.diagonal_apply,Equiv.apply_eq_iff_eq,
    Units.val_zpow_eq_zpow_val,Function.comp_apply]
  change g (if i = j then
    (algebraMap F (TMA.B F) t.val) ^ e ((σ g).symm i) else 0) = _
  split
  · rw [map_zpow₀,AlgEquiv.commutes]; rfl
  rw [map_zero]

lemma rel_of_pt {x : GM n E} {v e : Fin n → ℤ} {t : Eˣ}
    (ht : Function.Injective (fun j : ℤ => t ^ j))
    (he : x.val * WY.pt e t * x.inv = WY.pt v t) : WN.Rel v e x.val := by
  have he' : WY.pt v t * x.val = x.val * WY.pt e t := by
    rw [←he,mul_assoc,x.inv_val,mul_one]
  intro i j hj
  have hij := congrArg (fun l : M n E => l i j) he'
  simp only [WY.pt,Matrix.diagonal_mul,Matrix.mul_diagonal] at hij
  apply ht
  apply Units.ext
  exact mul_right_cancel₀ hj (hij.trans (mul_comm _ _))

lemma rot_pt (hd : ∀ t, A.ds (A.ch c a t)) (g : TMA.G F) (t : Fˣ) :
    (rotated A a g).val * WY.pt (grade A.w c ∘ (A.σ g).symm) (embedUnit t) *
      (rotated A a g).inv = WY.pt (grade A.w c) (embedUnit t) := by
  rw [←ga_pt,rot_tw,←ch_eq,(hd t).2 g,ch_eq,conj_cancel]

lemma fixed_rot (hp : Pinned A u τ L) (hdom : Dominant A.D A.h c)
    (hd : ∀ t, A.ds (A.ch c a t)) (t : Fˣ)
    (ht : Function.Injective (fun j : ℤ => embedUnit t ^ j)) :
    A.fixed c := by
  intro g
  obtain ⟨b,hb⟩ := permutation_grade hp.modelG (A.σ g) (hp.stable g).2.1 c
  apply dominant_fixed hp.modelG hp.regular hdom (A.σ g) (hp.fixed g) hb
  let x := rotated A a g
  have hr : WN.Rel (grade A.w c) (grade A.w b) x.val := by
    rw [hb]
    exact rel_of_pt ht (rot_pt hd g t)
  have hm : x⁻¹ ∈ A.G := A.G.inv_mem (rot_mem hp a g)
  exact USieg.orbit_of_align hp.modelG hp.regular _ ht (mats_mem hm)
    (USieg.aligns_of_rel (rev_rel hr) ((Matrix.isUnit_iff_isUnit_det _).mp x⁻¹.isUnit))

lemma block_rot [Infinite F] (hc : A.fixed c) (hd : ∀ t, A.ds (A.ch c a t))
    (g : TMA.G F) : WG.block (grade A.w c) (rotated A a g).val := by
  have hg : grade A.w c ∘ (A.σ g).symm = grade A.w c := by
    funext i
    exact (hc g ((A.σ g).symm i)).symm.trans
      (congrArg (grade A.w c) ((A.σ g).apply_symm_apply i))
  intro i j hij
  by_contra hn
  apply hij
  apply LiuWeyl.WY.zpow_eq_ext (k:=F)
  intro t
  have he := rot_pt hd g t
  rw [hg] at he
  have he' := congrArg (fun y => y * (rotated A a g).val) he
  rw [mul_assoc,(rotated A a g).inv_val,mul_one] at he'
  have he'' := congrArg (fun y : M n (TMA.B F) => y i j) he'
  simp only [WY.pt,Matrix.diagonal_mul,Matrix.mul_diagonal] at he''
  apply (algebraMap F (TMA.B F)).injective
  simp only [Units.val_zpow_eq_zpow_val,map_zpow₀]
  simp only [Units.val_zpow_eq_zpow_val] at he''
  exact mul_right_cancel₀ hn (he''.symm.trans (mul_comm _ _))

end
end DualSupport.DuSat
end

section
/- A dominant representative can be chosen over the separable closure:
twisting an arbitrary Weyl representative by Frobenius preserves its zero
pattern and the integral defining equations. -/
namespace DualSupport.DuSat
noncomputable section
open ResearchSupport.Defs.Ramanujan SatakeData SatakeData.Cartan LiuWeyl
open scoped Classical
variable {F k E : Type} [Field F] [Field k] [Field E] {n r : ℕ}
    {u : Fin n → Lattice r} {τ : W F n} {L : Subgroup (GM n k)}
    {A : Data F n r} {b c : Lattice r} {a a' : A.G}

lemma infinite_parameter (p : ℕ) [Fact p.Prime] (F : Type) [Field F]
    [Algebra (RatFunc (ZMod p)) F] :
    ∃ t : Fˣ, Function.Injective (fun j : ℤ => embedUnit t ^ j) := by
  let i := algebraMap (RatFunc (ZMod p)) F
  let j := (algebraMap F (TMA.B F)).comp i
  let t := Units.mk0 (i RatFunc.X) ((map_ne_zero _).mpr RatFunc.X_ne_zero)
  refine ⟨t,injective_zpow_iff_not_isOfFinOrder.mpr
    (injective_pow_iff_not_isOfFinOrder.mp ?_)⟩
  intro a b h
  have he : j RatFunc.X ^ a = j RatFunc.X ^ b := by
    have he := congrArg Units.val h
    simp only [Units.val_pow_eq_pow_val] at he
    exact he
  rw [←map_pow,←map_pow] at he
  have he' := j.injective he
  have hp : Polynomial.X ^ a = (Polynomial.X : Polynomial (ZMod p)) ^ b :=
    IsFractionRing.injective (Polynomial (ZMod p)) (RatFunc (ZMod p)) (by
      simpa [RatFunc.algebraMap_X] using he')
  simpa using congrArg Polynomial.natDegree hp

lemma dominant_change (p : ℕ) [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F]
    (hp : Pinned A u τ L) (b : Lattice r) :
    ∃ c : Lattice r, Dominant A.D A.h c ∧
    ∃ y : A.G, sep y.val.val ∧ WN.Rel (grade A.w c) (grade A.w b) y.val.val := by
  let _ : CharP F p := CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F)
    p (Fact.out : p.Prime).ne_zero
  let _ : CharP (TMA.B F) p := CharP.of_ringHom_of_ne_zero (algebraMap F (TMA.B F))
    p (Fact.out : p.Prime).ne_zero
  obtain ⟨c,hd,ρ,hρ⟩ := choose_dominant hp.modelG b A.h
  obtain ⟨x,hx⟩ := ρ.property
  have he : WN.Rel (grade A.w c) (grade A.w b) x.val := by
    rw [hρ]
    exact (WeylStep.moved_entries ρ x hx ⟨grade A.w b,hp.modelG.grade_co b⟩).1
  obtain ⟨l,hl⟩ := (RPar.eventually_sep p F x.val).exists
  have hi : RPar.Roots.Integral A.G := ⟨A.S,hp.equations⟩
  obtain ⟨y,hy,ey⟩ := hi.map (iterateFrobenius (TMA.B F) p l) x.val x.property.1
  refine ⟨c,hd,⟨y,hy⟩,?_,?_⟩
  · change sep y.val
    rw [ey]
    exact fun i j => mem_separableClosure_iff.mp (hl i j)
  change WN.Rel _ _ y.val
  rw [ey]
  exact he.map _

lemma preserve_noncentral (hp : Pinned A u τ L)
    (hb : ∃ d ∈ A.D, pairing d.1 b ≠ 0)
    {y : A.G} (hy : WN.Rel (grade A.w c) (grade A.w b) y.val.val) :
    ∃ d ∈ A.D, pairing d.1 c ≠ 0 := by
  by_contra! hc
  have hblock (x : M n (TMA.B F)) (hx : x ∈ mats A.G) : WG.block (grade A.w b) x := by
    obtain ⟨x,hx,rfl⟩ := hx
    have hm := mats_mem (A.G.mul_mem (A.G.mul_mem y.property hx) (A.G.inv_mem y.property))
    have hr : WN.Rel (grade A.w c) (grade A.w c) (y.val.val*x.val*y.val.inv) :=
      fun i j hn => by_contra fun he => hn (USieg.central_block hp.modelG c hc hm i j he)
    have hz := USieg.rel_mul (USieg.rel_mul (rev_rel (x:=y.val) hy) hr) hy
    rw [conj_cancel y.val x.val] at hz
    exact fun i j hn => by_contra fun h => hn (hz i j h)
  obtain ⟨⟨d,e⟩,hd,hne⟩ := hb
  obtain ⟨⟨_,x,hx⟩,_,_⟩ := (hp.modelG.2.2.2.2.2.2 d e).mp hd
  obtain ⟨i,j,hn,he⟩ := Std.pin_entry hx
  have hn' : grade A.w b i ≠ grade A.w b j := by
    change pairing d b ≠ 0 at hne
    rw [←he,pairing_sub] at hne
    exact sub_ne_zero.mp hne
  exact hn (WG.lie_zero_coord (lie_of_pin hx) (fun x hx => hblock _ hx _ _ hn'))

lemma ch_change (h : WN.Rel (grade A.w c) (grade A.w b) (a'.val.inv*a.val.val)) (t : Fˣ) :
    A.ch b a t = A.ch c a' t := by
  let y := a'.val⁻¹*a.val
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp y.isUnit
  have he := USieg.aligns_of_rel (x:=y.val) h hu (embedUnit t)
  rw [WC.ad,Matrix.inv_eq_right_inv y.val_inv] at he
  rw [ch_eq,ch_eq,←he]
  have hy : a'.val.val*y.val = a.val.val := by
    change _ * (a'.val.inv*a.val.val) = _
    rw [←mul_assoc,a'.val.val_inv,one_mul]
  have hy' : y.inv*a'.val.inv = a.val.inv := by
    change a.val.inv*a'.val.val * _ = _
    rw [mul_assoc,a'.val.val_inv,mul_one]
  rw [←mul_assoc a'.val.val,←mul_assoc a'.val.val,hy,mul_assoc _ y.inv,hy']

theorem standard (p : ℕ) [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F]
    (hp : Pinned A u τ L) (hb : ∃ d ∈ A.D, pairing d.1 b ≠ 0)
    (a : A.G) (hsep : sep a.val.val) (hrat : ∀ t, A.ds (A.ch b a t)) :
    ∃ (c : Lattice r) (a' : A.G), Dominant A.D A.h c ∧
      (∃ d ∈ A.D, pairing d.1 c ≠ 0) ∧ A.fixed c ∧ sep a'.val.val ∧
      (∀ t, A.ch b a t = A.ch c a' t) ∧
      WN.Rel (grade A.w c) (grade A.w b) (a'.val.inv * a.val.val) := by
  obtain ⟨c,hc,y,hy,hrel⟩ := dominant_change p hp b
  let a' := a*y⁻¹
  have hm : WN.Rel (grade A.w c) (grade A.w b) (a'.val.inv * a.val.val) := by
    change WN.Rel _ _ (y.val.val * a.val.inv * a.val.val)
    rwa [mul_assoc,a.val.inv_val,mul_one]
  have he := ch_change (a:=a) (a':=a') hm
  obtain ⟨t,ht⟩ := infinite_parameter p F
  have hfix := fixed_rot hp hc (a:=a') (fun t => (he t) ▸ hrat t) t ht
  exact ⟨c,a',hc,preserve_noncentral hp hb (y:=y) hrel,hfix,
    sep_mul hsep (sep_inv (a:=y.val) hy),he,hm⟩

end
end DualSupport.DuSat
end

section
namespace DualSupport.DuSat
noncomputable section
open ResearchSupport.Defs.Ramanujan SatakeData SatakeData.Cartan LiuWeyl Filter Topology
open scoped Classical
variable {F k E : Type} [Field F] [Field k] [Field E] {n r : ℕ}
    {u : Fin n → Lattice r} {τ : W F n} {L : Subgroup (GM n k)}
    {A : Data F n r} {c : Lattice r} {a : A.G}

lemma simple_lift {D : Pairs r} {h : Lattice r} (hd : Dominant D h c)
    {d : Lattice r × Lattice r}
    (hs : simple (D.filter fun d => pairing d.1 c = 0) h d) : simple D h d := by
  obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hs.1
  obtain ⟨hm,hz⟩ := Finset.mem_filter.mp h₁
  refine ⟨Finset.mem_filter.mpr ⟨hm,h₂⟩,?_⟩
  intro x hx y hy he
  obtain ⟨h₃,h₄⟩ := Finset.mem_filter.mp hx
  obtain ⟨h₅,h₆⟩ := Finset.mem_filter.mp hy
  have hn := hd x h₃ h₄
  have hn' := hd y h₅ h₆
  have he' : pairing d.1 c = pairing x.1 c + pairing y.1 c := by
    simp only [he,pairing,Pi.add_apply,add_mul,Finset.sum_add_distrib]
  exact hs.2 x (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h₃,by omega⟩,h₄⟩)
    y (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h₅,by omega⟩,h₆⟩) he

lemma pin_lift {v : Fin n → ℤ} {b : Lattice r} {z : M n k}
    (h : pin (Std.leviGroup L v) u b z) : pin L u b z :=
  ⟨h.1,h.2.1,fun f hf => h.2.2 f (fun g hg => hf g hg.1)⟩

lemma dual_filter (hp : Pinned A u τ L) (c : Lattice r) :
    (A.D.filter fun d => pairing d.1 c = 0).image Prod.swap =
    (A.D.image Prod.swap).filter (fun d => pairing d.1 (dualHeight A.w c) = 0) := by
  have hz (d : Lattice r × Lattice r) (hd : d ∈ A.D) :
      pairing d.2 (dualHeight A.w c) = 0 ↔ pairing d.1 c = 0 := by
    have he := hp.modelG.gram_identity c hd
    constructor
    · intro h
      rw [h,mul_zero] at he
      exact (mul_eq_zero.mp he.symm).resolve_left (hp.modelG.gram_square_pos hd).ne'
    intro h
    rw [h,mul_zero] at he
    omega
  ext d
  constructor
  · intro h
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hm,h₀⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hm,(hz e hm).mpr h₀⟩
  intro h
  obtain ⟨hm,h₀⟩ := Finset.mem_filter.mp h
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hm
  exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨he,(hz e he).mp h₀⟩)

lemma rot_lc (hp : Pinned A u τ L) (a : A.G) : IsLocallyConstant (rotated A a) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have hne : Tendsto (fun g' : TMA.G F => g⁻¹ * g') (𝓝 g) (𝓝 1) :=
    inv_mul_cancel g ▸ (continuous_const.mul continuous_id).tendsto g
  have hσ : ∀ᶠ g' : TMA.G F in 𝓝 g, A.σ g' = A.σ g := by
    filter_upwards [hne.eventually (hp.openKer.eventually_mem A.σ.ker.one_mem)] with g' hg'
    change A.σ (g⁻¹ * g') = 1 at hg'
    rw [map_mul,map_inv,inv_mul_eq_one] at hg'
    exact hg'.symm
  have hev (x : TMA.B F) : ∀ᶠ g' : TMA.G F in 𝓝 g, g' x = g x := by
    have hopen := stabilizer_isOpen_of_isIntegral (K:=F) x
    filter_upwards [hne.eventually (hopen.eventually_mem (MulAction.stabilizer (TMA.G F) x).one_mem)]
      with g' hg'
    change g.symm (g' x) = x at hg'
    exact g.symm_apply_eq.mp hg'
  have hmate : ∀ᶠ g' : TMA.G F in 𝓝 g, ∀ i j, g' (a.val.val i j) = g (a.val.val i j) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => hev _
  filter_upwards [hσ,hp.locallyConstant.eventually_eq g,hmate] with g' hg' hd he
  have heq : RPar.ga A.σ g' a.val.val = RPar.ga A.σ g a.val.val := by
    ext i j
    rw [RPar.ga_apply,RPar.ga_apply,map_inv,map_inv,hg',he]
  apply Units.ext
  rw [rot_val,rot_val,heq,hd]

end
end DualSupport.DuSat
end

section
namespace DualSupport.DuSat
noncomputable section
open ResearchSupport.Defs.Ramanujan SatakeData SatakeData.Cartan LiuWeyl
open scoped Classical
variable {F k : Type} [Field F] [Field k] {n r : ℕ}
    {u : Fin n → Lattice r} {τ : W F n} {L : Subgroup (GM n k)}
    {A : Data F n r} {c : Lattice r} {a : A.G}

def leviData [Infinite F] (hp : Pinned A u τ L) (hc : A.fixed c)
    (a : A.G) (hrat : ∀ t, A.ds (A.ch c a t)) : Data F n r where
  S := EisMod.blockEqs A.S (grade A.w c)
  w := A.w
  D := A.D.filter (fun d => pairing d.1 c = 0)
  h := A.h
  G := Std.leviGroup A.G (grade A.w c)
  d := fun g => ⟨rotated A a g,rot_mem hp a g,block_rot hc hrat g⟩
  σ := A.σ

lemma tw_change [Infinite F] (hp : Pinned A u τ L) (hc : A.fixed c)
    (a : A.G) (hrat : ∀ t, A.ds (A.ch c a t)) (g : TMA.G F) (x : M n (TMA.B F)) :
    (leviData hp hc a hrat).tw g x = a.val.inv * A.tw g (a.val.val*x*a.val.inv) * a.val.val := by
  rw [Data.tw_eq]
  exact rot_tw A a g x

lemma ds_change [Infinite F] (hp : Pinned A u τ L) (hc : A.fixed c)
    (a : A.G) (hsep : sep a.val.val) (hrat : ∀ t, A.ds (A.ch c a t)) (x : M n (TMA.B F)) :
    (leviData hp hc a hrat).ds x ↔ A.ds (a.val.val*x*a.val.inv) := by
  have hs := sep_inv (a:=a.val) hsep
  constructor
  · intro hx
    refine ⟨sep_mul (sep_mul hsep hx.1) hs,fun g => ?_⟩
    have e := hx.2 g
    rw [tw_change] at e
    exact (conj_cancel a.val⁻¹ _).symm.trans (congrArg (fun y => a.val.val*y*a.val.inv) e)
  intro hx
  refine ⟨?_,fun g => ?_⟩
  · have h := sep_mul (sep_mul hs hx.1) hsep
    rwa [conj_cancel] at h
  rw [tw_change,hx.2 g,conj_cancel]

set_option maxHeartbeats 350000 in
theorem levi [Infinite F] [IsAlgClosed k] (hp : Pinned A u τ L)
    (hc : A.fixed c) (hdom : Dominant A.D A.h c)
    (a : A.G) (hsep : sep a.val.val) (hrat : ∀ t, A.ds (A.ch c a t)) :
    ∃ (A₀ : Data F n r) (L₀ : Subgroup (GM n k)),
      Pinned A₀ u τ L₀ ∧ L₀ ≤ L ∧ A₀.w=A.w ∧ A₀.h=A.h ∧ A₀.σ=A.σ ∧
      A₀.D=A.D.filter (fun d=>pairing d.1 c = 0) ∧
      A₀.S=EisMod.blockEqs A.S (grade A.w c) ∧
      (∀ x, x∈A₀.G ↔ x∈A.G ∧ ∀ i j, grade A.w c i ≠ grade A.w c j → x.val i j=0) ∧
      (∀ g, (A₀.d g).val.val = a.val.inv*(A.d g).val.val*RPar.ga A.σ g a.val.val) ∧
      (∀ x, A₀.ds x ↔ A.ds (a.val.val*x*a.val.inv)) := by
  let A₀ := leviData hp hc a hrat
  let L₀ := Std.leviGroup L (grade u (dualHeight A.w c))
  refine ⟨A₀,L₀,?_,fun _ h => h.1,rfl,rfl,rfl,rfl,rfl,fun _ => Iff.rfl,fun _ => rfl,
    ds_change hp hc a hsep hrat⟩
  have hL := Std.levi_model hp.modelL (dualHeight A.w c)
  rw [← dual_filter hp] at hL
  refine ⟨hp.dim,?_,Std.levi_model hp.modelG c,hL,?_,hp.openKer,hp.fixed,?_,?_,?_,?_,?_,?_⟩
  · intro g
    change (g ∈ A.G ∧ WG.block (grade A.w c) g.val) ↔ ICv.good (EisMod.blockEqs A.S (grade A.w c)) g
    rw [EisMod.blockEqs_iff,← hp.equations]
    rfl
  · exact fun d hd => hp.regular d (Finset.mem_filter.mp hd).1
  · intro g
    obtain ⟨he,hg,hl,hp',he'⟩ := hp.stable g
    refine ⟨he,?_,?_,hp',he'⟩
    · intro x hx
      obtain ⟨y,hy,hey⟩ := hg x hx.1
      refine ⟨y,⟨hy,?_⟩,hey⟩
      intro i j hij
      obtain ⟨i,rfl⟩ := (A.σ g).surjective i
      obtain ⟨j,rfl⟩ := (A.σ g).surjective j
      rw [hey]
      apply hx.2
      rwa [hc g,hc g] at hij
    intro x hx
    obtain ⟨y,hy,hey⟩ := hl x hx.1
    refine ⟨y,⟨hy,?_⟩,hey⟩
    intro i j hij
    rw [hey]
    have hf := grade_dualHeight A.w u c (A.σ g⁻¹) (τ g⁻¹) (hp.stable g⁻¹).2.2.2.1 (hc g⁻¹)
    exact hx.2 _ _ (by rwa [hf,hf])
  · exact fun d hd t ht => hp.pinL d (simple_lift hdom hd) t (pin_lift ht)
  · exact fun d hd t ht => hp.pinG d (simple_lift hdom hd) t (pin_lift ht)
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    exact ((rot_lc hp a).eventually_eq g).mono fun _ h => Subtype.ext h
  · intro g x hx hs
    have hi := sep_inv (a:=a.val) hsep
    have hm := A.G.mul_mem (A.G.mul_mem a.property hx.1) (A.G.inv_mem a.property)
    have hss : sep (a.val.val*x.val*a.val.inv) := sep_mul (sep_mul hsep hs) hi
    have htw : sep (A.tw g (a.val.val*x.val*a.val.inv)) :=
      hp.sep g (a.val*x*a.val⁻¹) hm hss
    rw [tw_change]
    exact sep_mul (sep_mul hi htw) hsep
  intro g h x hx
  have hm := A.G.mul_mem (A.G.mul_mem a.property hx.1) (A.G.inv_mem a.property)
  have hlaw : A.tw (g*h) (a.val.val*x.val*a.val.inv) =
      A.tw g (A.tw h (a.val.val*x.val*a.val.inv)) := hp.law g h (a.val*x*a.val⁻¹) hm
  have hcan (y : M n (TMA.B F)) : a.val.val*(a.val.inv*y*a.val.val)*a.val.inv = y :=
    conj_cancel a.val⁻¹ y
  rw [tw_change,tw_change,tw_change,hcan,hlaw]

end
end DualSupport.DuSat
end

section
namespace DualSupport.DuSat
noncomputable section
open ResearchSupport.Defs.Ramanujan SatakeData LiuWeyl
open scoped Classical
variable {F E : Type} [Field F] [Field E] {n r : ℕ}
    {V : Place F → ValuationSubring (TMA.B F)}
    {A : Data F n r} {b c : Lattice r} {a a' : A.G}

lemma depth_change {p q g : GM n E} {v w : Fin n → ℤ}
    (h : WN.Rel v w (q.inv*p.val)) (h' : WN.Rel w v (p.inv*q.val))
    (hx : RadA.depth w 1 ((MulAut.conj p⁻¹) g)) :
    RadA.depth v 1 ((MulAut.conj q⁻¹) g) := by
  have ht : WN.High v (1 : ℕ) ((q⁻¹*p).val*(((MulAut.conj p⁻¹) g).val-1)*(p⁻¹*q).val) :=
    h.transfer h' hx
  have e : q⁻¹*p*((MulAut.conj p⁻¹) g)*(p⁻¹*q) = (MulAut.conj q⁻¹) g := by
    simp only [MulAut.conj_apply,inv_inv,mul_assoc,mul_inv_cancel_left]
  have e' : q⁻¹*p*(p⁻¹*q)=1 := by group
  rw [mul_sub,mul_one,sub_mul,← Units.val_mul,← Units.val_mul,← Units.val_mul,e,e',
    Units.val_one] at ht
  exact ht

lemma frame_rel (C : Sites V n) (v : Place F)
    (h : WN.Rel (grade A.w c) (grade A.w b) (a'.val.inv*a.val.val)) :
    WN.Rel (grade A.w c) (grade A.w b) ((C.frame A a' v).inv*(C.frame A a v).val) := by
  have e : (C.frame A a' v)⁻¹ * (C.frame A a v) =
      Units.map (TMA.coeV (V v)).mapMatrix.toMonoidHom (a'.val⁻¹*a.val) := by
    rw [Sites.frame,Sites.frame,mul_inv_rev,mul_assoc,inv_mul_cancel_left,map_mul,map_inv]
  change WN.Rel _ _ ((C.frame A a' v)⁻¹ * (C.frame A a v)).val
  rw [e]
  exact h.map _

theorem rad_iff (C : Sites V n)
    (hrel : WN.Rel (grade A.w c) (grade A.w b) (a'.val.inv*a.val.val)) :
    ∀ x, C.rad A b a x ↔ C.rad A c a' x := by
  intro x
  rw [C.rad_iff_depth,C.rad_iff_depth]
  have hf := fun v => frame_rel (a:=a) (a':=a') C v hrel
  have hg := fun v => frame_rel (a:=a') (a':=a) C v (b:=c) (c:=b)
    (rev_rel (x:=a'.val⁻¹*a.val) hrel)
  exact ⟨fun h v => depth_change (g:=(x v).val) (hf v) (hg v) (h v),
    fun h v => depth_change (g:=(x v).val) (hg v) (hf v) (h v)⟩

end
end DualSupport.DuSat
end

section
/- If both a diagonal torus and its conjugate are defined over the
local field, projection onto the equal-weight entries in the transition
matrix can be done with local matrix operations. We kill all the nonzero
weight differences one at a time. -/
namespace DualSupport.DuSat
noncomputable section
open ResearchSupport.Defs.Ramanujan SatakeData SatakeData.Cartan LiuWeyl
open scoped Classical
variable {F E : Type} [Field F] [Field E] {n : ℕ}

def wt (ι : F →+* E) (t : Fˣ) (w : Fin n → ℤ) : M n E :=
  Matrix.diagonal (fun i => ι (t.val ^ w i))

lemma wt_act (ι : F →+* E) (t : Fˣ) (w : Fin n → ℤ)
    (Z : M n E) (i j : Fin n) :
    (wt ι t⁻¹ w * Z * wt ι t w) i j = ι (t.val ^ (w j - w i)) * Z i j := by
  rw [wt,wt,Matrix.mul_diagonal,Matrix.diagonal_mul,Units.val_inv_eq_inv_val,
    zpow_sub₀ t.ne_zero,div_eq_mul_inv,inv_zpow,map_mul,map_inv₀]
  ring

set_option maxHeartbeats 500000 in
lemma local_slice (ι : F →+* E) (t : Fˣ) (w : Fin n → ℤ)
    (ht : Function.Injective (fun j : ℤ => t.val ^ j))
    (S : Set (M n E))
    (hm : ∀ {x y}, x ∈ S → y ∈ S → x*y ∈ S)
    (hs : ∀ {x y}, x ∈ S → y ∈ S → x-y ∈ S)
    (hc : ∀ (c : F) {x}, x ∈ S → ι c • x ∈ S)
    (h1 : 1 ∈ S) (hd : wt ι t⁻¹ w ∈ S)
    (Y : GM n E) (hy : Y.inv * wt ι t w * Y.val ∈ S) :
    EisSat.slice w Y.inv * Y.val ∈ S := by
  have aux (s : Finset ℤ) :
      ∃ Z : M n E, Z * Y.val ∈ S ∧
        (∀ i j, w i = w j → Z i j = Y.inv i j) ∧
        (∀ i j, w i ≠ w j → w j - w i ∈ s → Z i j = 0) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨Y.inv,by rwa [Y.inv_val],fun _ _ _ => rfl,by simp⟩
    | @insert d s _ ih =>
      obtain ⟨Z,hZ,hdiag,hzero⟩ := ih
      by_cases h : d = 0
      · refine ⟨Z,hZ,hdiag,fun i j hn hij => hzero i j hn ?_⟩
        exact (Finset.mem_insert.mp hij).resolve_left (by omega)
      have hn : 1 - t.val ^ d ≠ 0 := sub_ne_zero.mpr fun he => h (ht (by dsimp; rw [←he,zpow_zero]))
      let R := ι ((1 - t.val ^ d)⁻¹) • (wt ι t⁻¹ w * Z * wt ι t w - ι (t.val ^ d) • Z)
      have entry (i j : Fin n) :
          R i j = (1 - ι (t.val ^ d))⁻¹ *
            (ι (t.val ^ (w j - w i)) - ι (t.val ^ d)) * Z i j := by
        simp only [R,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul,wt_act,map_inv₀,
          map_sub,map_one]
        ring
      refine ⟨R,?_,?_,?_⟩
      · have he : wt ι t⁻¹ w * Z * wt ι t w * Y.val =
            wt ι t⁻¹ w * (Z*Y.val) * (Y.inv * wt ι t w * Y.val) := by
          have hy' (x : M n E) : Y.val*(Y.inv*x)=x := by rw [←mul_assoc,Y.val_inv,one_mul]
          simp only [mul_assoc,hy']
        unfold R
        rw [Matrix.smul_mul,sub_mul,Matrix.smul_mul,he]
        exact hc _ (hs (hm (hm hd hZ) hy) (hc _ hZ))
      · intro i j hij
        have hn' := (map_ne_zero ι).mpr hn
        rw [map_sub,map_one] at hn'
        rw [entry,hij,sub_self,zpow_zero,map_one,inv_mul_cancel₀ hn',one_mul,hdiag i j hij]
      intro i j hn' hij
      rw [entry]
      rcases Finset.mem_insert.mp hij with hd' | hd'
      · rw [hd',sub_self,mul_zero,zero_mul]
      rw [hzero i j hn' hd',mul_zero]
  obtain ⟨Z,hZ,he,hz⟩ := aux (Finset.univ.image (fun ij : Fin n × Fin n => w ij.2 - w ij.1))
  have hZ' : EisSat.slice w Y.inv = Z := by
    ext i j
    rw [EisSat.slice,Matrix.of_apply]
    split
    · next h => exact (he i j h).symm
    next h => exact (hz i j h (Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩)).symm
  rwa [hZ']

end
end DualSupport.DuSat
end

section
namespace DualSupport.DuSat
noncomputable section
open ResearchSupport.Defs.Ramanujan SatakeData SatakeData.Cartan LiuWeyl
open scoped Classical
variable {F k : Type} [Field F] [Field k] {n r : ℕ}
    {u : Fin n → Lattice r} {τ : W F n} {L : Subgroup (GM n k)}
    {A : Data F n r} {c : Lattice r}
    {V : Place F → ValuationSubring (TMA.B F)} {C : Sites V n} {v : Place F}
    {σ : W F n} {R : ValuationSubring (TMA.B F)} {w : Fin n → ℤ}

def locus (σ : W F n) (R : ValuationSubring (TMA.B F)) : Set (M n (TMA.E R)) :=
  closure (TMA.source (fun _ => 1) σ (TMA.coeV R))

lemma locus_iff (hC : Valid A C) (hqs : A.qs (V v) (C.j v)) (x : GM n (TMA.E (V v))) :
    x ∈ C.H v ↔ ICv.good A.S x ∧ x.val ∈ locus A.σ (V v) := by
  rw [hC.subgroup,locus,← localSet_eq]
  exact and_congr_right fun h => hqs.2 x h

lemma locus_one : (1 : M n (TMA.E R)) ∈ locus σ R :=
  subset_closure ⟨1,TMA.fone _ _,(map_one _).symm⟩

lemma locus_mul {x y : M n (TMA.E R)}
    (hx : x ∈ locus σ R) (hy : y ∈ locus σ R) : x*y ∈ locus σ R :=
  TMA.smulM _ _ _ hx hy

lemma locus_sub {x y : M n (TMA.E R)}
    (hx : x ∈ locus σ R) (hy : y ∈ locus σ R) : x-y ∈ locus σ R := by
  let S := TMA.source (fun _ => 1) σ (TMA.coeV R)
  have h : (x,y) ∈ closure (S ×ˢ S) := by rw [closure_prod_eq]; exact ⟨hx,hy⟩
  refine map_mem_closure (f:=fun z : M n (TMA.E R) × M n (TMA.E R) => z.1-z.2)
    (continuous_fst.sub continuous_snd) h ?_
  rintro ⟨_,_⟩ ⟨⟨a,ha,rfl⟩,⟨b,hb,rfl⟩⟩
  exact ⟨_,TMA.fsub _ _ ha hb,(map_sub _ _ _).symm⟩

lemma locus_scalar (s : F) {x : M n (TMA.E R)} (hx : x ∈ locus σ R) :
    TMA.emb R s • x ∈ locus σ R := by
  refine map_mem_closure (f:=fun y : M n (TMA.E R) => TMA.emb R s • y)
    (continuous_pi fun i => continuous_pi fun j =>
      continuous_const.mul (continuous_id.matrix_elem i j)) hx ?_
  rintro _ ⟨a,ha,rfl⟩
  refine ⟨algebraMap F (TMA.B F) s • a,⟨?_,?_⟩,?_⟩
  · intro i j
    rw [Matrix.smul_apply,smul_eq_mul,←mem_separableClosure_iff]
    exact mul_mem ((separableClosure F (TMA.B F)).algebraMap_mem s)
      (mem_separableClosure_iff.mpr (ha.1 i j))
  · intro g
    rw [TMA.tw_smul,AlgEquiv.commutes,ha.2]
  ext i j
  simp only [Matrix.smul_apply,smul_eq_mul,RingHom.mapMatrix_apply,Matrix.map_apply,
    map_mul,TMA.emb,RingHom.comp_apply]

lemma wt_eq (t : Fˣ) (w : Fin n → ℤ) (R : ValuationSubring (TMA.B F)) :
    wt (TMA.emb R) t w = (TMA.coeV R).mapMatrix (WY.pt w (embedUnit t)) := by
  ext i j
  by_cases h : i=j
  · subst j
    simp only [wt,WY.pt,Matrix.diagonal_apply_eq,RingHom.mapMatrix_apply,Matrix.map_apply,
      Units.val_zpow_eq_zpow_val,TMA.emb,RingHom.comp_apply,map_zpow₀]
    rfl
  simp [wt,WY.pt,Matrix.diagonal_apply_ne _ h]

lemma locus_wt (hw : ∀ g i, w (σ g i) = w i) (t : Fˣ) :
    wt (TMA.emb R) t w ∈ locus σ R := by
  rw [wt_eq]
  exact subset_closure ⟨_,(RadA.fix_eq _).mpr (RadA.descTor hw t),rfl⟩

lemma locus_slice (p : ℕ) [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F]
    (hw : ∀ g i, w (σ g i) = w i) (Y : GM n (TMA.E R))
    (hY : ∀ t, Y.inv * wt (TMA.emb R) t w * Y.val ∈ locus σ R) :
    EisSat.slice w Y.inv * Y.val ∈ locus σ R := by
  obtain ⟨t,ht⟩ := infinite_parameter p F
  have hn : Function.Injective (fun j : ℤ => t.val ^ j) := by
    intro i j h
    apply ht
    apply Units.ext
    simp only [Units.val_zpow_eq_zpow_val]
    have he := congrArg (algebraMap F (TMA.B F)) h
    rw [map_zpow₀,map_zpow₀] at he
    exact he
  exact local_slice _ t w hn _ locus_mul locus_sub locus_scalar locus_one (locus_wt hw _) Y (hY t)

lemma locus_move {Y x : GM n (TMA.E R)}
    (hY : ∀ t, Y.inv * wt (TMA.emb R) t w * Y.val ∈ locus σ R)
    (hx : x.val ∈ locus σ R) :
    ∀ t, (Y*x).inv * wt (TMA.emb R) t w * (Y*x).val ∈ locus σ R := by
  intro t
  have h := locus_mul (locus_mul (TMA.sinvM (fun _ => 1) σ _ x hx) (hY t)) hx
  change x.inv * Y.inv * _ * (Y.val*x.val) ∈ _
  simpa only [mul_assoc] using h

set_option maxHeartbeats 650000 in
lemma locus_frame (hp : Pinned A u τ L) (hC : Valid A C)
    (hqs : A.qs (V v) (C.j v)) (a : A.G) (hrat : ∀ t, A.ds (A.ch c a t)) (t : Fˣ) :
    (C.frame A a v).val * wt (TMA.emb (V v)) t (grade A.w c) * (C.frame A a v).inv
      ∈ locus A.σ (V v) := by
  let e := TMA.coeV (V v)
  let j := C.j v
  let b := ICv.mp e a.val
  let Y := C.frame A a v
  obtain ⟨x,hx,he⟩ := hp.modelG.grade_co c (embedUnit t)
  let g := Y * ICv.mp e x * Y⁻¹
  have hg : ICv.good A.S g :=
    (InnerRad.conj_good hp e (InnerRad.frame_good hp hC a v) (ICv.mp e x)).mpr
      (ICv.go e ((hp.equations x).mp hx))
  have hwt : (ICv.mp e x).val = wt (TMA.emb (V v)) t (grade A.w c) := by
    rw [wt_eq,←he]; rfl
  have heq : j.inv*g.val*j.val = e.mapMatrix (A.ch c a t) := by
    have h : g = j*(b*ICv.mp e x*b⁻¹)*j⁻¹ := by
      change j*b * ICv.mp e x * (j*b)⁻¹ = _
      group
    rw [h]
    change j.inv*(j.val*(b*ICv.mp e x*b⁻¹).val*j.inv)*j.val = _
    rw [conj_cancel j,ch_eq,←he,map_mul,map_mul]
    rfl
  have hl : g.val ∈ localSet A.σ (fun _ => 1) (V v) := by
    apply (hqs.2 g hg).mp
    rw [heq,localSet_eq]
    exact subset_closure ⟨_,(A.ds_iff _).mp (hrat t),rfl⟩
  rw [localSet_eq] at hl
  rw [←hwt]
  exact hl

end
end DualSupport.DuSat
end

section
/- The open subset used for simultaneous Gauss decomposition contains
the identity. The matrix and its inverse entries are coordinate functions. -/
namespace DualSupport.DuSat
noncomputable section
open ResearchSupport.Defs.Ramanujan SatakeData SatakeData.Cartan LiuWeyl LiuWeyl.WN
open scoped Classical
variable {E : Type} [Field E] {n : ℕ}

def panel (w : Fin n → ℤ) (Y : GM n E) : M n E := EisSat.slice w Y.inv * Y.val

lemma panel_one (w : Fin n → ℤ) : panel w (1 : GM n E) = 1 := by
  change EisSat.slice w 1 * (1 : M n E) = 1
  rw [EisSat.slice_one,one_mul]

lemma pair_poly (w : Fin n → ℤ) (z : GM n E) :
    ∃ f : MvPolynomial (Bi n) E, ∀ x : GM n E,
      MvPolynomial.eval (ICv.coord x) f =
        minor w (z*x).val * minor w (panel w (z*x)) * (panel w (z*x)).det := by
  let Z : M n (MvPolynomial (Bi n) E) := z.val.map MvPolynomial.C
  let Z' : M n (MvPolynomial (Bi n) E) := z.inv.map MvPolynomial.C
  let T : M n (MvPolynomial (Bi n) E) := Matrix.of fun i j => MvPolynomial.X (true,i,j)
  let T' : M n (MvPolynomial (Bi n) E) := Matrix.of fun i j => MvPolynomial.X (false,i,j)
  let R := Matrix.of (fun i j => if w i = w j then (T'*Z') i j else 0)
  let Y := Z*T
  let B := R*Y
  refine ⟨minor w Y * minor w B * B.det,fun x => ?_⟩
  let e := MvPolynomial.eval (ICv.coord x)
  have heZ : Z.map e = z.val := by ext i j; simp [Z,e]
  have heZ' : Z'.map e = z.inv := by ext i j; simp [Z',e]
  have heT : T.map e = x.val := by ext i j; simp [T,e,ICv.coord]
  have heT' : T'.map e = x.inv := by ext i j; simp [T',e,ICv.coord]
  have heY : Y.map e = (z*x).val := by rw [show Y=Z*T from rfl,Matrix.map_mul,heZ,heT]; rfl
  have heR : R.map e = EisSat.slice w (z*x).inv := by
    have hj : (T'*Z').map e = (z*x).inv := by rw [Matrix.map_mul,heT',heZ']; rfl
    ext i j
    unfold R
    rw [Matrix.map_apply,Matrix.of_apply,EisSat.slice,Matrix.of_apply,← hj]
    split
    · rfl
    rw [map_zero]
  have heB : B.map e = panel w (z*x) := by rw [show B=R*Y from rfl,Matrix.map_mul,heR,heY]; rfl
  change e _ = _
  rw [map_mul,map_mul,map_minor,map_minor,RingHom.map_det,RingHom.mapMatrix_apply,
    heY,heB]

theorem dense_pair (H P : Subgroup (GM n E)) (hd : DescJ.Dense H P)
    (w : Fin n → ℤ) (z : GM n E) (hz : z ∈ P) :
    ∃ x : H, OpenCell w (z*x.val).val ∧
      OpenCell w (panel w (z*x.val)) ∧ IsUnit (panel w (z*x.val)) := by
  obtain ⟨f,hf⟩ := pair_poly w z
  by_contra hn
  have hv (x : GM n E) (hx : x ∈ H) : MvPolynomial.eval (ICv.coord x) f = 0 := by
    rw [hf]
    by_contra h
    have h₁ := left_ne_zero_of_mul h
    exact hn ⟨⟨x,hx⟩,minor_ne.mp (left_ne_zero_of_mul h₁),
      minor_ne.mp (right_ne_zero_of_mul h₁),
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul h))⟩
  have he := hd f hv z⁻¹ (P.inv_mem hz)
  rw [hf,mul_inv_cancel,panel_one,Units.val_one,minor_one,Matrix.det_one,one_mul,one_mul] at he
  exact one_ne_zero he

end
end DualSupport.DuSat
end

section
/- The local lower factor is recovered by reducing the equal-weight panel.
The remaining high matrix is cut along the diagonal blocks. -/
namespace DualSupport.DuSat
noncomputable section
open ResearchSupport.Defs.Ramanujan SatakeData SatakeData.Cartan LiuWeyl LiuWeyl.WN
open scoped Classical
variable {F k E : Type} [Field F] [Field k] [Field E] {n r : ℕ}
    {u : Fin n → Lattice r} {τ : W F n} {L : Subgroup (GM n k)}
    {A : Data F n r} {c : Lattice r}
    {V : Place F → ValuationSubring (TMA.B F)} {C : Sites V n} {v : Place F}
    {w : Fin n → ℤ}

lemma panel_lower (Y : GM n E)
    (hopen : OpenCell w (panel w Y)) (hunit : IsUnit (panel w Y))
    {q z : M n E} (hq : High w 0 q) (hz : Lower w z) (he : q*Y.val=z) :
    z = reduce w (panel w Y) * panel w Y := by
  let S := EisSat.slice w Y.inv
  have hs : IsUnit S := by
    have hi := hunit.mul Y⁻¹.isUnit
    change IsUnit (S*Y.val*Y.inv) at hi
    rwa [mul_assoc,Y.val_inv,mul_one] at hi
  have hh : High w 0 S := by
    intro i j hij
    exact ite_eq_right (show w i ≠ w j by omega)
  have he' : q*S⁻¹*panel w Y=z := by
    change q*S⁻¹*(S*Y.val)=z
    rw [mul_assoc,←mul_assoc S⁻¹,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hs),
      one_mul,he]
  have hq' : High w 0 (q*S⁻¹) := hq.mul (hh.inv hs)
  have hl : Lower w (q*S⁻¹*panel w Y) := he'.symm ▸ hz
  rw [UPar.reduce_unique hopen hunit hq' hl] at he'
  exact he'.symm

lemma high_of_panel (hp : Pinned A u τ L) (hC : Valid A C)
    (hqs : A.qs (V v) (C.j v)) (hc : A.fixed c)
    (Y : GM n (TMA.E (V v))) (hY : ICv.good A.S Y)
    (hopen : OpenCell (grade A.w c) Y.val)
    (hpane : OpenCell (grade A.w c) (panel (grade A.w c) Y))
    (hunit : IsUnit (panel (grade A.w c) Y))
    (hloc : panel (grade A.w c) Y ∈ locus A.σ (V v)) :
    ∃ t : C.H v, High (grade A.w c) 0 (Y*t.val).val := by
  let e := TMA.coeV (V v)
  let _ := e.toAlgebra
  obtain ⟨q,z,hq,hz,he,hqu,hzu,_,hzg⟩ := big_cell (group A.G) (hp.modelG.grade_co c)
    Y.val (point_of_good hp.equations _ hY) Y.isUnit hopen
  have hl : z ∈ locus A.σ (V v) := by
    rw [panel_lower Y hpane hunit hq hz he]
    exact locus_mul (UPar.reduce_loc (σ:=A.σ) e hc hloc hpane hunit) hloc
  have hm : hzu.unit ∈ C.H v := (locus_iff hC hqs _).mpr
    ⟨good_of_point hp.equations _ hzg,hl⟩
  have h : hqu.unit * Y = hzu.unit := Units.ext he
  refine ⟨⟨_,(C.H v).inv_mem hm⟩,?_⟩
  change High _ 0 (Y*hzu.unit⁻¹).val
  rw [←h,mul_inv_rev,←mul_assoc,mul_inv_cancel,one_mul]
  exact EisSat.high_inv (x:=hqu.unit) hq

lemma trim_high (p : ℕ) [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F]
    (hp : Pinned A u τ L) (hC : Valid A C) (hqs : A.qs (V v) (C.j v))
    (hc : A.fixed c) (Y : GM n (TMA.E (V v))) (hY : ICv.good A.S Y)
    (hhigh : High (grade A.w c) 0 Y.val)
    (hloc : ∀ t, Y.inv * wt (TMA.emb (V v)) t (grade A.w c) * Y.val ∈ locus A.σ (V v)) :
    ∃ x : C.H v, ∃ j : GM n (TMA.E (V v)), Y⁻¹ = x.val*j ∧
      ICv.good (EisMod.blockEqs A.S (grade A.w c)) j := by
  let e := TMA.coeV (V v)
  let _ := e.toAlgebra
  let j := EisSat.cutUnit (grade A.w c) Y hhigh
  have hj : ICv.good A.S j := EisSat.cut_good hp.equations hp.modelG c e hY hhigh
  have h : j⁻¹ * Y ∈ C.H v := by
    obtain ⟨P,hP⟩ := ICv.groupE e A.S A.G hp.equations
    exact (locus_iff hC hqs _).mpr
      ⟨(hP _).mp (P.mul_mem (P.inv_mem ((hP _).mpr hj)) ((hP _).mpr hY)),locus_slice p hc Y hloc⟩
  refine ⟨⟨_,(C.H v).inv_mem h⟩,j⁻¹,?_,(EisMod.blockEqs_iff _).mpr ⟨?_,?_⟩⟩
  · change Y⁻¹ = (j⁻¹*Y)⁻¹*j⁻¹
    group
  · obtain ⟨P,hP⟩ := ICv.groupE e A.S A.G hp.equations
    exact (hP _).mp (P.inv_mem ((hP _).mpr hj))
  intro i l hij
  exact ite_eq_right hij

end
end DualSupport.DuSat
end

section
namespace DualSupport.DuSat
noncomputable section
open ResearchSupport.Defs.Ramanujan SatakeData SatakeData.Cartan LiuWeyl LiuWeyl.WN
open EnvB ITw
open scoped Classical
variable {F k : Type} [Field F] [Field k] {n r : ℕ}
    {u : Fin n → Lattice r} {τ : W F n} {L : Subgroup (GM n k)}
    {A : Data F n r} {c : Lattice r}
    {V : Place F → ValuationSubring (TMA.B F)} {C : Sites V n} {v : Place F}

set_option maxHeartbeats 900000 in
lemma choose_panel (p : ℕ) [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F]
    [FunctionField (ZMod p) F]
    (hp : Pinned A u τ L) (hC : Valid A C) (hqs : A.qs (V v) (C.j v))
    (a : A.G) (c : Lattice r) :
    ∃ x : C.H v, let Y := (C.frame A a v)⁻¹ * x.val
      OpenCell (grade A.w c) Y.val ∧ OpenCell (grade A.w c) (panel (grade A.w c) Y) ∧
      IsUnit (panel (grade A.w c) Y) := by
  have : CharP F p := CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F)
    p (Fact.out : p.Prime).ne_zero
  have : Infinite (RatFunc (ZMod p)) :=
    Infinite.of_injective _ (RatFunc.algebraMap_injective (ZMod p))
  have : Infinite F := Infinite.of_injective _ (algebraMap (RatFunc (ZMod p)) F).injective
  have : (vanI (EnvB.pts A.G)).IsPrime := primeI hp.modelG.1
  let _ := (TMA.coeV (V v)).toAlgebra
  obtain ⟨P,hP⟩ := ICv.groupE (TMA.coeV (V v)) A.S A.G hp.equations
  have hd := DescJ.rational_dense p hp.openKer hp.equations (fun g => (hp.stable g).2.1)
    (v:=v) (hC.comap v) (H:=C.H v) (locus_iff hC hqs) hP
  exact dense_pair (C.H v) P hd (grade A.w c) (C.frame A a v)⁻¹
    (P.inv_mem ((hP _).mpr (InnerRad.frame_good hp hC a v)))

set_option maxHeartbeats 900000 in
theorem raw_chart (p : ℕ) [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F]
    [FunctionField (ZMod p) F]
    (hp : Pinned A u τ L) (hC : Valid A C) (hqs : A.qs (V v) (C.j v))
    (hc : A.fixed c) (a : A.G) (hrat : ∀ t, A.ds (A.ch c a t)) :
    ∃ x : C.H v, ∃ j : GM n (TMA.E (V v)), C.frame A a v = x.val * j ∧
      ICv.good (EisMod.blockEqs A.S (grade A.w c)) j := by
  let _ := (TMA.coeV (V v)).toAlgebra
  obtain ⟨P,hP⟩ := ICv.groupE (TMA.coeV (V v)) A.S A.G hp.equations
  have hmem (x : C.H v) : x.val ∈ P ∧ x.val.val ∈ locus A.σ (V v) := by
    rw [hP]
    exact (locus_iff hC hqs x.val).mp x.property
  obtain ⟨x,hx,hx',hu⟩ := choose_panel p hp hC hqs a c
  let Y := (C.frame A a v)⁻¹ * x.val
  have hY : Y ∈ P := P.mul_mem (P.inv_mem ((hP _).mpr (InnerRad.frame_good hp hC a v))) (hmem x).1
  have hloc : ∀ t, Y.inv * wt (TMA.emb (V v)) t (grade A.w c) * Y.val ∈ locus A.σ (V v) :=
    locus_move (Y:=(C.frame A a v)⁻¹) (x:=x.val) (locus_frame hp hC hqs a hrat) (hmem x).2
  obtain ⟨t,ht⟩ := high_of_panel hp hC hqs hc Y ((hP _).mp hY) hx hx' hu
    (locus_slice p hc Y hloc)
  obtain ⟨z,j,he,hj⟩ := trim_high p hp hC hqs hc (Y*t.val)
    ((hP _).mp (P.mul_mem hY (hmem t).1)) ht (locus_move (x:=t.val) hloc (hmem t).2)
  refine ⟨x*t*z,j,?_,hj⟩
  change C.frame A a v = x.val*t.val*z.val*j
  rw [mul_assoc _ z.val,←he]
  unfold Y
  group

end
end DualSupport.DuSat
end

section
/- The good-place chart can be chosen integral whenever the original
frame is integral. The Iwasawa decomposition is applied after the descent
of the block flag, so only the good-place hypothesis is used. -/
namespace DualSupport.DuSat
noncomputable section
open ResearchSupport.Defs.Ramanujan SatakeData SatakeData.Cartan LiuWeyl LiuWeyl.WN
open scoped Classical
variable {F k E : Type} [Field F] [Field k] [Field E] {n r : ℕ}
    {u : Fin n → Lattice r} {τ : W F n} {L : Subgroup (GM n k)}
    {A A₀ : Data F n r} {c : Lattice r} {ι : k ≃+* ℂ}
    {V : Place F → ValuationSubring (TMA.B F)} {C : Sites V n} {v : Place F}
    {w : Fin n → ℤ}

lemma block_slice {j : M n E} (hj : WG.block w j) : EisSat.slice w j = j := by
  ext i k
  rw [EisSat.slice,Matrix.of_apply]
  split
  · rfl
  next h => exact (hj i k h).symm

lemma cut_reg {R : ValuationSubring E} {x : GM n E} (h : High w 0 x.val)
    (hx : TMA.intPair R x) : TMA.intPair R (EisSat.cutUnit w x h) := by
  have hr {z : M n E} (hz : TMA.reg R z) : TMA.reg R (EisSat.slice w z) := by
    intro i j
    rw [EisSat.slice,Matrix.of_apply]
    split
    · exact hz i j
    exact R.zero_mem
  exact ⟨hr hx.1,hr hx.2⟩

lemma multiply_cut {R : ValuationSubring E} {x j : GM n E}
    (hx : High w 0 x.val) (hj : WG.block w j.val) (h : TMA.intPair R (x*j)) :
    TMA.intPair R (EisSat.cutUnit w x hx * j) := by
  have hj' := RPar.blk_high hj
  have hh : High w 0 (x*j).val := hx.mul hj'
  have he : EisSat.cutUnit w (x*j) hh = EisSat.cutUnit w x hx * j := by
    apply Units.ext
    change EisSat.slice w (x.val*j.val) = EisSat.slice w x.val * j.val
    rw [EisSat.slice_mul hx hj',block_slice hj]
  rw [←he]
  exact cut_reg hh h

set_option maxHeartbeats 850000 in
theorem local_chart (p : ℕ) [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F]
    [FunctionField (ZMod p) F]
    (hp : Pinned A u τ L) (hC : Valid A C) (hqs : A.qs (V v) (C.j v))
    (hAt : At A C ι v) (hc : A.fixed c) (hdom : Dominant A.D A.h c)
    (a : A.G) (hrat : ∀ t, A.ds (A.ch c a t))
    (hS : A₀.S = EisMod.blockEqs A.S (grade A.w c)) :
    ∃ x : C.H v, ∃ j : GM n (TMA.E (V v)), C.frame A a v = x.val * j ∧ ICv.good A₀.S j ∧
      (TMA.intPair (TMA.O (V v)) (C.frame A a v) → TMA.intPair (TMA.O (V v)) j) := by
  obtain ⟨x,j,hx,hj⟩ := raw_chart p hp hC hqs hc a hrat
  obtain ⟨hj,hblk⟩ := (EisMod.blockEqs_iff j).mp hj
  obtain ⟨b,e,hb,y,hy,hxy⟩ := hAt.decomp x⁻¹
  have hlocal := Sites.good_local hC v hqs
  have hb₀ := ((hlocal _).mp b.property).1
  have hi : High (grade A.w c) 0 b.val.val :=
    EisSat.upper_mem hp.equations hp.modelG hp.regular hdom (TMA.coeV (V v)) hb₀ hb
  let z := b⁻¹
  have hz : High (grade A.w c) 0 z.val.val := EisSat.high_inv (x:=b.val) hi
  let t := EisSat.cutUnit (grade A.w c) z.val hz
  obtain ⟨hzG,hzL⟩ := (hlocal z.val).mp z.property
  have htG : ICv.good A.S t := EisSat.cut_good hp.equations hp.modelG c (TMA.coeV (V v)) hzG hz
  have ht : t ∈ C.H v := (hlocal _).mpr ⟨htG,EisSat.slice_local hc hzL⟩
  refine ⟨x * (⟨t,ht⟩ : C.H v)⁻¹,t*j,?_,?_,?_⟩
  · change C.frame A a v = x.val*t⁻¹*(t*j)
    rw [hx,mul_assoc,inv_mul_cancel_left]
  · let _ := (TMA.coeV (V v)).toAlgebra
    obtain ⟨P,hP⟩ := ICv.groupE (TMA.coeV (V v)) A.S A.G hp.equations
    have hbt : WG.block (grade A.w c) t.val := fun _ _ h => ite_eq_right h
    rw [hS,EisMod.blockEqs_iff]
    exact ⟨(hP _).mp (P.mul_mem ((hP _).mpr htG) ((hP _).mpr hj)),RPar.blk_mul hbt hblk⟩
  intro hr
  apply multiply_cut hz hblk
  have he : y*x = z := by
    have he' : x = (b*y)⁻¹ := by rw [←hxy,inv_inv]
    rw [he',mul_inv_rev,mul_inv_cancel_left]
  have he' : z.val*j = y.val*C.frame A a v := by
    rw [←he,hx]
    exact mul_assoc _ _ _
  rw [he']
  have hy' := (hC.level v y).mp hy
  exact ⟨TMA.rmul (fun i j => (hy' i j).1) hr.1,TMA.rmul hr.2 (fun i j => (hy' i j).2)⟩

end
end DualSupport.DuSat
end

section
namespace DualSupport.DuSat
noncomputable section
open ResearchSupport.Defs.Ramanujan SatakeData SatakeData.Cartan
open scoped Classical
variable {F k : Type} [Field F] [Field k] {n r : ℕ}
    {u : Fin n → Lattice r} {τ : W F n} {L : Subgroup (GM n k)}
    {A : Data F n r} {V : Place F → ValuationSubring (TMA.B F)} {C : Sites V n}
    {U : Set (Place F)} {ι : k ≃+* ℂ}
    {B : Place F → Subalgebra ℂ (Z k r → ℂ)} {z : Place F → Z k r} {f : C.Ad → ℂ}

lemma failure (hne : ¬ C.cusp A f) :
    ∃ b, (∃ d ∈ A.D, pairing d.1 b ≠ 0) ∧ ∃ a : A.G, sep a.val.val ∧
      (∀ t, A.ds (A.ch b a t)) ∧ ∃ x, FailsAt C A b a f x := by
  by_contra h
  refine hne (fun b hb a ha hr x => ?_)
  by_contra hf
  exact h ⟨b,hb,a,ha,hr,x,hf⟩

theorem smaller_charts (p : ℕ) [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F]
    [FunctionField (ZMod p) F] [IsAlgClosed k] (hp : Pinned A u τ L) (hC : Valid A C)
    (hU : Uᶜ.Finite) (hActive : Active A C ι U B z f) (hnoncusp : ¬ C.cusp A f) :
    ∃ (A₀ : Data F n r) (C₀ : Sites V n) (L₀ : Subgroup (GM n k)) (c : Lattice r) (a : A.G),
      A₀.D.card < A.D.card ∧ L₀ ≤ L ∧ Pinned A₀ u τ L₀ ∧
      ChartPair A A₀ C C₀ a c U ∧ ∃ g, Along C A c a ι U B z g := by
  have : Infinite (RatFunc (ZMod p)) :=
    Infinite.of_injective _ (RatFunc.algebraMap_injective (ZMod p))
  have : Infinite F := Infinite.of_injective _ (algebraMap (RatFunc (ZMod p)) F).injective
  obtain ⟨b,hb,a,ha,hr,x,hx⟩ := failure hnoncusp
  obtain ⟨c,a',hdom,hn,hc,hs,hch,hrel⟩ := standard p hp hb a ha hr
  have hrat : ∀ t, A.ds (A.ch c a' t) := fun t => (hch t) ▸ hr t
  have hf : FailsAt C A c a' f x := by
    have he : C.rad A b a = C.rad A c a' :=
      funext fun y => propext (rad_iff (a:=a) (a':=a') C hrel y)
    unfold FailsAt at hx ⊢
    rwa [he] at hx
  obtain ⟨A₀,L₀,hp₀,hl,hw,hh,hσ,hD,hS,_,_,hds⟩ := levi hp hc hdom a' hs hrat
  have hlevi : Levi A A₀ c a' := ⟨hs,hc,hdom,hS,hw,hh,hσ,hD,hds⟩
  have hqs (v) (hv : v ∈ U) := (hActive.sphere v hv).qs
  have hch : Levi.Charts A A₀ C a' U := by
    intro v hv
    have hAt := at_of p ι hp hC (hqs v hv) (hActive.sphere v hv).inertia
    exact local_chart p hp hC (hqs v hv) hAt hc hdom a' hrat hS
  obtain ⟨C₀,hC₀⟩ := Levi.sites p hlevi hp hp₀ hC hU hqs hch
  refine ⟨A₀,C₀,L₀,c,a',?_,hl,hp₀,hC₀,along p hp hC hActive c a' hs hrat x hf⟩
  rw [hD]
  obtain ⟨d,hd,hne⟩ := hn
  exact Finset.card_lt_card ⟨Finset.filter_subset _ _,fun h => hne (Finset.mem_filter.mp (h hd)).2⟩

end
end DualSupport.DuSat
end

section
namespace DualSupport

theorem reductionStep : ReductionStep := by
  intro p _ F k _ _ _ _ _ ι n r u V τ L U B z A C f hp hC hU hf hnot
  obtain ⟨A₀,C₀,L₀,c,a,hD,hL,hp₀,pair,g,hg⟩ := DuSat.smaller_charts p hp hC hU hf hnot
  obtain ⟨f₀,hf₀⟩ := pair.transfer p hp hp₀ hg
  exact ⟨A₀,C₀,L₀,f₀,hD,hL,hp₀,pair.right,hf₀⟩

end DualSupport
end
