-- Adapted from the community proof Conjectures.LanglandsBridges.V4RationalBorelInnerUntwisting in this repository.
-- Source revision 8fa8704ccaa999656a23ab15358d4ac9da0cd956, original Git blob 27b907d3d4b04609843975f2f450ec097977f0ad.
-- Import paths point to the compatible assembly copies. C3 is named PinOnlyC3 to avoid a declaration collision.
import Mathlib
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4MarkedTorusPinnedDescent.Forms
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4RationalParabolicRadicalConjugacy
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4IntegralAutomorphismInnerNormalization

namespace RBU
noncomputable section
open scoped Classical
open LiuWeyl LiuWeyl.WY LiuWeyl.WG LiuWeyl.WC LiuWeyl.WN
open Matrix Filter RPar RPar.Roots
open TcV (pts gd)
variable {k F : Type} [Field k] [Field F] {n r : ℕ}
variable {A : Set (M k n)} {v : Fin n → ℤ} {x y : M k n}

lemma normalP [Infinite k] (h : GroupData A) (hi : irred A) (hc : closed A)
    (hw : co A v) (hy : y ∈ A)
    (hp : ∀ x ∈ A, High v 0 x → High v 0 (ad y x)) : High v 0 y := by
  obtain ⟨u,hu,du,op⟩ := genericU h hi hc hw hw (fun _ _ _ _ _ h => h) hy
  let q := reduce v (y*u)
  have hq : q ∈ A := reduceMem h hc hw (prodG h hy hu) op
  have hh : High v 0 q := reduce_high _ _
  have uu := (h.group _ hu).1
  have qq := (h.group _ hq).1
  have hp' : High v 0 (q * (y*u)) := by
    apply lowerHigh (show Lower v (q * (y*u)) from reduce_lower op)
    intro a
    have hh' := hp _ (ad_mem h hu (hw a)) ((coHigh v v a).conj (du.hi (by decide)) uu)
    rw [ad_mul,ad_mul]
    exact hh'.conj hh qq
  have hn := (hh.inv qq).mul (hp'.mul ((du.hi (by decide)).inv uu))
  rwa [← Matrix.mul_assoc q,Matrix.mul_nonsing_inv_cancel_right _ _ (h.det hu),Matrix.nonsing_inv_mul_cancel_left _ _ (h.det hq)] at hn


variable {G : Subgroup (M k n)ˣ} {w : Fin n → TcV.X r} {D : Finset (TcV.X r × TcV.X r)} {h : TcV.X r}

lemma blockT [IsAlgClosed k] (H : Shape G w D) (hr : Reg D h)
    (hx : x ∈ pts G) (hb : block (degree w h) x) : WY.T (pts G) x := by
  let L := blocks (pts G) (degree w h)
  have hl : GroupData L := blk_data (gd G)
  have li : irred L := irr_block (gd G) H.irr H.closed (H.co h)
  have lc : closed L := blk_closed H.closed
  have hh (v) (hv : co (pts G) v) : High v 0 x := by
    have hv' : co L v := fun a => ⟨hv a,fun i j ne => Matrix.diagonal_apply_ne _ (fun e => ne (congrArg _ e))⟩
    refine transferHigh hl li lc hl.co_zero hv' ?_ ⟨hx,hb⟩ (fun i j p => False.elim (by simp at p))
    intro y hy i j hne hij
    have h' : lie (pts G) y := lie_mono (H:=L) (fun _ h => h.1) hy
    obtain ⟨b,hm⟩ := witness H h' (ne_of_apply_ne v hij.ne) hne
    have he : degree w h i = degree w h j := by
      by_contra ne
      exact hne (lie_zero_coord hy (fun _ he => he.2 i j ne))
    exact (hr _ hm (by change TcV.pair (w i-w j) h = 0; rw [pair_sub]; exact sub_eq_zero.mpr he)).elim
  refine ⟨hx,(fixed_co_iff_diag (torparam H) (maxt H) hx).mp ?_⟩
  intro v hv i j hne
  rcases hne.lt_or_gt with lt|lt
  · exact hh v hv i j (sub_neg.mpr lt)
  exact hh _ ((gd G).co_neg hv) i j (sub_neg.mpr (neg_lt_neg lt))


def mat (z : G) : M k n := z.val.val
lemma m_inj : Function.Injective (mat (G:=G)) := fun _ _ e => Subtype.ext (Units.ext e)
lemma m_pt (z : G) : mat z ∈ pts G := ⟨_,z.property,rfl⟩
lemma m_det (z : G) : IsUnit (mat z).det := (gd G).det (m_pt z)
lemma m_one : mat (1 : G) = 1 := rfl
lemma m_mul (z u : G) : mat (z*u) = mat z * mat u := rfl
lemma m_inv (z : G) : mat z⁻¹ = (mat z)⁻¹ := (TcV.un_inv _).symm
lemma m_conj (z u : G) : mat (z*u*z⁻¹) = ad (mat z) (mat u) := by
  rw [m_mul,m_mul,m_inv];rfl
lemma m_all (hx : x ∈ pts G) : ∃ z : G, mat z = x := by
  obtain ⟨g,hg,e⟩ := hx
  exact ⟨⟨g,hg⟩,e⟩

variable [Algebra F k] {σ : (k ≃ₐ[F] k) →* Equiv.Perm (Fin n)}

def ac (L : Frame σ (pts G) v) (g : k ≃ₐ[F] k) : G →* G where
  toFun z := (m_all (L.stable g _ (m_pt z))).choose
  map_one' := m_inj ((m_all (L.stable g _ (m_pt 1))).choose_spec.trans (map_one (ga σ g)))
  map_mul' := by
    intro z u
    apply m_inj
    rw [(m_all (L.stable g _ (m_pt (z*u)))).choose_spec,m_mul,m_mul,map_mul,
      (m_all (L.stable g _ (m_pt z))).choose_spec,(m_all (L.stable g _ (m_pt u))).choose_spec]

variable (L : Frame σ (pts G) v)
lemma act_m (g : k ≃ₐ[F] k) (z : G) : mat (ac L g z) = ga σ g (mat z) :=
  (m_all (L.stable g _ (m_pt z))).choose_spec
lemma act_one (z : G) : ac L 1 z = z := m_inj (by rw [act_m,ga_one])
lemma act_mul (g l : k ≃ₐ[F] k) (z : G) : ac L (g*l) z = ac L g (ac L l z) :=
  m_inj (by rw [act_m,act_m,act_m,ga_mul])
lemma act_onto (g : k ≃ₐ[F] k) : Function.Surjective (ac L g) :=
  fun z => ⟨ac L g⁻¹ z,by rw [←act_mul,mul_inv_cancel,act_one]⟩

lemma sep_g (g : k ≃ₐ[F] k) {a : k} (ha : a ∈ separableClosure F k) :
    g a ∈ separableClosure F k := by
  rw [mem_separableClosure_iff] at *
  exact (isSeparable_map_iff g.toAlgHom g.injective).mpr ha
lemma sep_ac (g : k ≃ₐ[F] k) (z : G) (hz : sep F (mat z)) : sep F (mat (ac L g z)) := by
  intro i j; rw [act_m,ga_apply]; exact sep_g g (hz _ _)
lemma sep_ginv {z : G} (hz : sep F (mat z)) : sep F (mat z⁻¹) := by
  rw [m_inv];exact hz.inv z.val.isUnit

def Clean (F : Type) [Field F] [Algebra F k] (z : G) :=
  ∀ b : G, sep F (mat b) → sep F (mat (z*b*z⁻¹))

lemma clean_of_sep {z : G} (hz : sep F (mat z)) : Clean F z :=
  fun _ h => (hz.mul h).mul (sep_ginv hz)
lemma clean_mul {z u : G} (hz : Clean F z) (hu : Clean F u) : Clean F (z*u) :=
  fun b hb => by
    rw [show z*u*b*(z*u)⁻¹ = z*(u*b*u⁻¹)*z⁻¹ by group]
    exact hz _ (hu b hb)


lemma contracted [Infinite F] {x : M k n} (hx : deep v 1 x)
    (hw : ∀ a : Fˣ, Commute x (pt v (baseUnit k a))) : x = 1 := by
  ext i j
  by_cases h : v i = v j
  · exact hx.entry (by omega)
  have hn : i ≠ j := fun e => h (congrArg _ e)
  rw [one_apply_ne hn]
  by_contra hne
  apply h
  refine zpow_eq_ext (k:=F) (fun a => ?_)
  have hp := congrArg (fun M : M k n => M i j) (hw a).eq
  simp only [pt,diagonal_mul,mul_diagonal] at hp
  apply (algebraMap F k).injective
  have he (s : ℤ) : algebraMap F k ((a ^ s : Fˣ) : F) =
      (↑((baseUnit k a)^s : kˣ) : k) := by rw [baseUnit,←map_zpow];rfl
  rw [he,he]
  rw [mul_comm (x i j)] at hp
  exact mul_right_cancel₀ hne hp.symm

lemma sep_rad [Infinite F] (z : G) (hd : deep v 1 (mat z))
    (ha : ∀ t : Fˣ, sep F (ad (mat z) (pt v (baseUnit k t)))) : sep F (mat z) := by
  let E := separableClosure F k
  have ne : (1 : k) ∉ (⊥ : Submodule E k) := by simp
  obtain ⟨l,hl,_⟩ := Submodule.exists_le_ker_of_notMem ne
  let f := (l 1)⁻¹ • l
  have hf : f 1 = 1 := by simp [f,hl]
  let P := fun x : M k n => Matrix.of fun i j => (f (x i j)).val
  let y := P (mat z)
  have hy : deep v 1 y := by
    apply deep.of_entry
    intro i j hij
    change (f (mat z i j)).val = _
    rw [hd.entry hij,Matrix.one_apply];split <;> simp [hf]
  have left (x a : M k n) (sx : sep F x) : P (x*a) = x * P a := by
    ext i j
    simp only [P,of_apply,Matrix.mul_apply,map_sum,IntermediateField.coe_sum]
    exact Finset.sum_congr rfl fun b _ => congrArg (fun q : E => q.val)
      (map_smul f (⟨_,sx i b⟩ : E) (a b j))
  have right (x a : M k n) (sx : sep F x) : P (a*x) = P a * x := by
    ext i j
    simp only [P,of_apply,Matrix.mul_apply,map_sum,IntermediateField.coe_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [mul_comm,mul_comm _ (x b j)]
    exact congrArg (fun q : E => q.val) (map_smul f (⟨_,sx b j⟩ : E) (a i b))
  have hy' : mat z⁻¹ * y = 1 := by
    rw [m_inv]
    apply contracted (F:=F) (((hd.inv (by decide)).prod hy (by decide)).1)
    intro a
    let t := pt v (baseUnit k a)
    have hzt : ad (mat z) t * mat z = mat z * t := by
      rw [ad,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (m_det z),mul_one]
    have he : ad (mat z) t * y = y * t := by
      have ht : sep F t := by
        unfold t
        intro i j
        by_cases h : i=j
        · subst j;rw [pt,diagonal_apply_eq,baseUnit,← map_zpow]
          exact E.algebraMap_mem _
        rw [pt,diagonal_apply_ne _ h];exact zero_mem _
      have hx := congrArg P hzt
      rwa [left _ _ (ha a),right _ _ ht] at hx
    change _ * t = t * _
    rw [Matrix.mul_assoc,←he,← Matrix.mul_assoc]
    unfold ad
    rw [← Matrix.mul_assoc,Matrix.nonsing_inv_mul_cancel_left _ _ (m_det z),Matrix.mul_assoc]
  have ye : mat z = y := by
    have he := congrArg (mat z * ·) hy'
    rwa [m_inv,←Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (m_det z),one_mul,mul_one,eq_comm] at he
  rw [ye]
  exact fun i j => (f _).property


def Diag (a : G) := WY.diag (mat a)
lemma dmul {a b : G} (ha : Diag a) (hb : Diag b) : Diag (a*b) := by
  unfold Diag;rw [m_mul,WY.diag_eq ha,WY.diag_eq hb,diagonal_mul_diagonal]
  exact fun _ _ ne => diagonal_apply_ne _ ne
lemma dinv {a : G} (ha : Diag a) : Diag a⁻¹ := by
  unfold Diag
  intro i j ne
  have hm := congrArg (fun p : M k n => p i j)
    (show mat a * mat a⁻¹ = 1 by rw [←m_mul,mul_inv_cancel,m_one])
  rw [WY.diag_eq ha,diagonal_mul,one_apply_ne ne] at hm
  exact (mul_eq_zero.mp hm).resolve_left (by
    intro he
    have h := congrArg (fun p : M k n => p i i)
      (show mat a * mat a⁻¹ = 1 by rw [←m_mul,mul_inv_cancel,m_one])
    rw [WY.diag_eq ha,diagonal_mul,he,zero_mul,one_apply_eq] at h
    exact zero_ne_one h)
lemma dga (g : k ≃ₐ[F] k) {a : G} (ha : Diag a) : Diag (ac L g a) := by
  intro i j ne
  rw [act_m,ga_apply,ha _ _ ((σ g⁻¹).injective.ne ne),map_zero]
lemma dhigh {a : G} (ha : Diag a) : High v 0 (mat a) :=
  fun _ _ hij => ha _ _ (fun e => (sub_neg.mp hij).ne (congrArg _ e))
lemma dcomm {x y : M k n} (hx : WY.diag x) (hy : WY.diag y) : Commute x y := by
  change x*y = y*x
  rw [WY.diag_eq hx,WY.diag_eq hy,diagonal_mul_diagonal,diagonal_mul_diagonal]
  congr 1;ext i;exact mul_comm _ _
lemma dfix {a : G} (ha : Diag a) (hy : WY.diag y) : ad (mat a) y = y := by
  rw [ad,(dcomm ha hy).eq,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (m_det a),mul_one]
lemma deep_conj {u a : G} {m : ℤ} (hu : deep v m (mat u)) (ha : Diag a) :
    deep v m (mat (a*u*a⁻¹)) := by
  have he : mat (a*u*a⁻¹)-1 = mat a * (mat u - 1) * mat a⁻¹ := by
    rw [mul_sub,mul_one,sub_mul,←m_mul,←m_mul,←m_mul,mul_inv_cancel,m_one]
  unfold deep
  rw [he]
  simpa using ((dhigh ha).mul (show High v m (mat u - 1) from hu)).mul (dhigh (dinv ha))

def Agree (a b : G) : Prop := ∀ x : G, a*x*a⁻¹ = b*x*b⁻¹

lemma rad_inj [Infinite k] (hw : co (pts G) v) {a b t s : G}
    (ha : deep v 1 (mat a)) (hb : deep v 1 (mat b)) (ht : Diag t) (hs : Diag s)
    (he : Agree (a*t) (b*s)) : a = b ∧ Agree t s := by
  have hu : mat b⁻¹ * mat a = 1 := by
    rw [m_inv]
    apply contracted (F:=k) (((hb.inv (by decide)).prod ha (by decide)).1)
    intro z
    obtain ⟨x,hx⟩ := m_all (hw (baseUnit k z))
    have eq := congrArg mat (he x)
    rw [m_conj,m_conj,hx,m_mul,m_mul,ad_mul,ad_mul,dfix ht (pt_diag _ _),
      dfix hs (pt_diag _ _)] at eq
    have hh := congrArg (fun X => (mat b)⁻¹ * X * mat a) eq
    simp only [ad] at hh
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul_cancel_right _ _ (m_det a)] at hh
    change _ * _ = _ * _
    rw [hh,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (m_det b),one_mul,
      Matrix.mul_assoc]
  have e : b⁻¹ * a = 1 := m_inj hu
  have e' := (inv_mul_eq_one.mp e).symm
  subst a
  refine ⟨rfl,fun x => ?_⟩
  have hh := congrArg (fun q => b⁻¹*q*b) (he x)
  group at hh
  simpa using hh


lemma splitB [Infinite F] [IsAlgClosed k] (H : Shape G w D) (hr : Reg D h)
    (L : Frame σ (pts G) (degree w h)) (z : G)
    (hz : High (degree w h) 0 (mat z)) (hs : Clean F z) :
    ∃ u t : G, deep (degree w h) 1 (mat u) ∧ Diag t ∧ z = u*t ∧
      sep F (mat u) ∧ Clean F t := by
  let v := degree w h
  obtain ⟨t,ht⟩ := m_all (ray_limit (gd G) H.closed L.co (m_pt z) hz)
  have dt : Diag t := (blockT H hr (m_pt t) (by rw [ht]; exact blk_ray hz)).2
  let u := z * t⁻¹
  have eq : z = u*t := (inv_mul_cancel_right z t).symm
  have hu : deep v 1 (mat u) := by
    have hh : High v 1 (mat z - mat t) := by
      intro i j he
      rw [Matrix.sub_apply,ht,sub_eq_zero]
      by_cases e : v i = v j
      · simp [WC.ray,show degree w h i = degree w h j from e]
      exact (hz i j (by change v i - v j < 0;omega)).trans ((blk_ray hz) i j e).symm
    have he : mat u - 1 = (mat z - mat t) * mat t⁻¹ := by
      rw [sub_mul,←m_mul,←m_mul,mul_inv_cancel,m_one]
    unfold deep
    rw [he]
    simpa using hh.mul (dhigh (dinv dt))
  have su : sep F (mat u) := by
    apply sep_rad (v:=v) u hu
    intro a
    obtain ⟨b,hb⟩ := m_all (L.co (baseUnit k a))
    have hh := hs b (by rw [hb]; exact (L.diag a).1)
    rw [m_conj,hb,eq,m_mul,ad_mul,dfix dt (pt_diag _ _)] at hh
    exact hh
  refine ⟨u,t,hu,dt,eq,su,?_⟩
  have hh := clean_mul (clean_of_sep (sep_ginv su)) hs
  rwa [eq,inv_mul_cancel_left] at hh

def Coc (L : Frame σ (pts G) v) (z : (k ≃ₐ[F] k) → G) :=
  ∀ g l, Agree (z (g*l)) (z g * ac L g (z l))

lemma diag_coc [Infinite k] {z t u : (k ≃ₐ[F] k) → G} (hc : Coc L z)
    (he : ∀ g, z g = u g * t g) (hu : ∀ g, deep v 1 (mat (u g)))
    (ht : ∀ g, Diag (t g)) :
    Coc L t ∧ ∀ g l, u (g*l) = u g * (t g * ac L g (u l) * (t g)⁻¹) := by
  suffices ∀ g l, u (g*l) = u g * (t g * ac L g (u l) * (t g)⁻¹) ∧
      Agree (t (g*l)) (t g * ac L g (t l)) from
    ⟨fun g l => (this g l).2,fun g l => (this g l).1⟩
  intro g l
  have hd : deep v 1 (mat (ac L g (u l))) := by
    rw [act_m];exact ga_deep L.deg g (hu l)
  refine rad_inj L.co (hu (g*l)) ?_ (ht (g*l)) (dmul (ht g) (dga L g (ht l))) ?_
  · rw [m_mul];exact ((hu g).prod (deep_conj hd (ht g)) (by decide)).1
  rw [←he,show u g * (t g * ac L g (u l) * (t g)⁻¹) * (t g * ac L g (t l)) =
    z g * ac L g (z l) by rw [he,he,map_mul];group]
  exact hc _ _


section Support
open Orbit4 PinnedJet PinRigidity PinBundle ResearchSupport.Defs.Ramanujan.PinOnlyC3 FL ST

def Shares (w : Fin n → Xr r) (J : AddSubgroup (Xr r)) (a : G) :=
  ∀ i j, mat a i j ≠ 0 → w i - w j ∈ J

variable {J : AddSubgroup (Xr r)}
lemma shares_mul {a b : G} (ha : Shares w J a) (hb : Shares w J b) : Shares w J (a*b) := by
  intro i j hn
  rw [m_mul,Matrix.mul_apply] at hn
  obtain ⟨z,_,hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  rw [← sub_add_sub_cancel (w i) (w z) (w j)]
  exact J.add_mem (ha i z (left_ne_zero_of_mul hz)) (hb z j (right_ne_zero_of_mul hz))

lemma shares_d {a : G} (ha : Diag a) : Shares w J a := by
  intro i j hn
  have he := Classical.byContradiction fun h => hn (ha i j h)
  rw [he,sub_self];exact J.zero_mem

lemma shares_root [IsAlgClosed k] {a : Xr r} {T : TorusChart r G} {U : k → G}
    (ht : ∀ t, (T.t t).val = tor w t)
    (hu : RootMap T G a (fun s => (U s).val)) (ha : a ∈ J) (s : k) :
    Shares w J (U s) := by
  intro i j hn
  obtain ⟨A,g,_,_,_,hc,hg⟩ := from_rootMap hu
  have h : g.val i j ≠ 0 := by
    intro he
    apply hn
    unfold mat
    have ehg : plug s g = (U s).val := hg s
    rw [←ehg,plug_val,polyVal_apply,he,map_zero]
  obtain ⟨m,hm⟩ : ∃ m, (g.val i j).coeff m ≠ 0 := by
    by_contra! e
    exact h (Polynomial.ext (fun d => (e d).trans (Polynomial.coeff_zero _).symm))
  rw [(PinMatrix.weight_iff T.t ht (m • a) _).mpr (cmat_weight hc.eqv m) i j hm]
  exact J.nsmul_mem ha _

lemma shares_pair [IsAlgClosed k] {a : Xr r} {T : TorusChart r G} {U : k → G}
    (ht : ∀ t, (T.t t).val = tor w t)
    (hu : RootMap T G a (fun s => (U s).val)) (ha : a ∈ J) (s : k) :
    Shares w J (U s) ∧ Shares w J (U s)⁻¹ := by
  rw [← show U (-s) = (U s)⁻¹ from Subtype.ext (RootOver.ray_inv hu s)]
  exact ⟨shares_root ht hu ha _,shares_root ht hu ha _⟩


set_option maxHeartbeats 1000000 in
lemma all_shares [IsAlgClosed k] (H : Shape G w D) (hr : Reg D h)
    (hj : ∀ a ∈ IAN.SimpR D h, a ∈ J) (z : G) : Shares w J z := by
  let Δ := IAN.SimpR D h
  have hg : PinBundle.Model G w D := H
  obtain ⟨T,ht⟩ := PinLines.torus hg
  have hpick (x : Xr r) : ∃ b u, x ∈ Δ → (x,b) ∈ D ∧ pinning G w x u := by
    by_cases hx : x ∈ Δ
    · obtain ⟨b,hb,_⟩ := IAN.pick hx
      obtain ⟨u,hu⟩ := ((hg.2.2.2.2.2.2 x b).mp hb).1.2
      exact ⟨b,u,fun _ => ⟨hb,hu⟩⟩
    · exact ⟨0,0,fun h' => (hx h').elim⟩
  choose d p hd using hpick
  obtain ⟨Y,Z,hp⟩ := PinFlag.family hg ht d (fun x hx => (hd x hx).1) p (fun x hx => (hd x hx).2)
  have hr1 := (PinHeight.primary hg ht h hr).1
  have e1 := PinExtreme.primary_iff hg ht h hr
  have dens := PinDense.density hg ht ⟨_,hr1,fun x => (e1 x).mpr⟩ hp
  have Hs (g : G) (gm : g ∈ Subgroup.closure (generators (TSet G w) Δ Y Z)) :
      Shares w J g ∧ Shares w J g⁻¹ := by
    induction gm using Subgroup.closure_induction with
    | one =>
      have dg : Diag (1:G) := by intro i j ne;exact Matrix.one_apply_ne ne
      exact ⟨shares_d dg,shares_d (dinv dg)⟩
    | mul x y _ _ hx hy =>
      rw [show (x*y)⁻¹ = y⁻¹*x⁻¹ by group]
      exact ⟨shares_mul hx.1 hy.1,shares_mul hy.2 hx.2⟩
    | inv x _ hx => rw [inv_inv];exact hx.symm
    | mem x hx =>
      rcases hx with ⟨t,he⟩|⟨a,ha,s,rfl|rfl⟩
      · have dg : Diag x := by
          unfold Diag mat;rw [he];exact fun _ _ ne => Matrix.diagonal_apply_ne _ ne
        exact ⟨shares_d dg,shares_d (dinv dg)⟩
      · exact shares_pair ht (hp a ha).pos (hj a ha) s
      · exact shares_pair ht (hp a ha).neg (J.neg_mem (hj a ha)) s
  intro i j hn
  by_contra bad
  have hz := dens (MvPolynomial.X (true,i,j)) (fun g hm => by
    rw [MvPolynomial.eval_X]
    exact show mat g i j = 0 from by_contra (fun h => bad ((Hs g hm).1 i j h))) z
  rw [MvPolynomial.eval_X] at hz
  exact hn hz
end Support


abbrev Val (t : Fin r → kˣ) (a : TcV.X r) := (TcV.ev t a).val

def Scales (w : Fin n → TcV.X r) (z : G) (t : Fin r → kˣ) :=
  ∀ (x : G) i j, mat (z*x*z⁻¹) i j = Val t (w i - w j) * mat x i j

lemma scal_eq {t : Fin r → kˣ} {a : G} (he : mat a = TcV.T w t) :
    Scales w a t := by
  have hi : mat a⁻¹ = diagonal (fun i => (TcV.ev t (w i)).inv) := by
    rw [m_inv,he]
    apply Matrix.inv_eq_right_inv
    rw [TcV.T,Matrix.diagonal_mul_diagonal]
    simp
  intro z i j
  rw [m_mul,m_mul,he,hi,TcV.T,Matrix.mul_diagonal,Matrix.diagonal_mul,Val,TcV.ev_sub,div_eq_mul_inv,
    Units.val_mul]
  exact mul_right_comm _ _ _

lemma scales_rep (H : Shape G w D) {z : G} (hz : Diag z) :
    ∃ t, Scales w z t := by
  obtain ⟨t,ht⟩ := torus H _ ⟨m_pt z,hz⟩
  exact ⟨t,scal_eq ht⟩

lemma val_nz (t : Fin r → kˣ) (a : TcV.X r) : Val t a ≠ 0 := Units.ne_zero _
lemma val_sub (t : Fin r → kˣ) (a b : TcV.X r) : Val t (a-b) = Val t a / Val t b := by
  rw [Val,TcV.ev_sub,Units.val_div_eq_div_val]

lemma val_0 (t : Fin r → kˣ) : Val t 0 = 1 := by simp [Val,TcV.ev]

lemma all_scal [IsAlgClosed k] (H : Shape G w D) (hr : Reg D h)
    {P : TcV.X r → Prop} (hz : P 0) (hsub : ∀ a b, P a → P b → P (a-b))
    (hs : ∀ a ∈ IAN.SimpR D h, P a) (z : G) :
    ∀ i j, mat z i j ≠ 0 → P (w i - w j) := by
  have addP (a b : TcV.X r) (ha : P a) (hb : P b) : P (a+b) := by
    simpa using hsub a (0-b) ha (hsub _ _ hz hb)
  have negP (a : TcV.X r) (ha : P a) : P (-a) := by
    simpa using hsub _ _ hz ha
  let J : AddSubgroup (TcV.X r) :=
    ⟨⟨⟨{a | P a},fun {a b} => addP a b⟩,hz⟩,fun {a} => negP a⟩
  exact all_shares (J:=J) H hr hs z

def Small (F : Type) [Field F] [Algebra F k] (w : Fin n → TcV.X r) (t : Fin r → kˣ)
    (G : Subgroup (M k n)ˣ) := ∀ z : G, ∀ i j, mat z i j ≠ 0 → Val t (w i - w j) ∈ separableClosure F k

lemma small_of_simple [IsAlgClosed k] (H : Shape G w D) (hr : Reg D h)
    {t : Fin r → kˣ} (hs : ∀ a ∈ IAN.SimpR D h, Val t a ∈ separableClosure F k) :
    Small F w t G := by
  refine all_scal H hr (P:=fun a => Val t a ∈ separableClosure F k) ?_ ?_ hs
  · rw [val_0];exact one_mem _
  intro a b ha hb
  rw [val_sub]
  exact div_mem ha hb

lemma clean_small {t : Fin r → kˣ} {z : G} (ht : Scales w z t) (hs : Small F w t G) :
    Clean F z := by
  intro x hx i j
  rw [ht]
  by_cases e : mat x i j = 0
  · rw [e,mul_zero];exact zero_mem _
  exact mul_mem (hs x i j e) (hx i j)


lemma rel_fix [Normal F k] (E : IntermediateField F k) (g : k ≃ₐ[F] k) (a : RPar.Hom E) :
    (rep E (relab E g a))⁻¹ * (g * rep E a) ∈ E.fixingSubgroup := by
  apply (E.mem_fixingSubgroup_iff _).mpr
  intro z hz
  have eq : rep E (relab E g a) z = g (rep E a z) := by
    change rep E (relab E g a) (⟨z,hz⟩ : E).val = g (rep E a (⟨z,hz⟩ : E).val)
    rw [rep_val,rep_val]; rfl
  rw [AlgEquiv.mul_apply,AlgEquiv.mul_apply,←eq];exact AlgEquiv.symm_apply_apply _ _

lemma choose_sep [Infinite F] (E : IntermediateField F k) [FiniteDimensional F E]
    [Fintype (RPar.Hom E)] {ι : Type} [Finite ι] (c : ι → RPar.Hom E → k)
    (hc : ∀ i a, c i a ≠ 0) :
    ∃ z : E, (∀ a : RPar.Hom E, a z ∈ separableClosure F k) ∧
      ∀ i, (∑ a : RPar.Hom E, c i a * a z) ≠ 0 := by
  let C := separableClosure F E
  let φ : RPar.Hom E → C →ₐ[F] k := fun a => a.comp C.val
  have hφ : Function.Injective φ := by
    intro a b h
    have eq := IsPurelyInseparable.injective_comp_algebraMap C E k
    have eq' : a.toRingHom = b.toRingHom := by
      apply eq
      exact congrArg AlgHom.toRingHom h
    exact AlgHom.ext (fun x => DFunLike.congr_fun eq' x)
  let f := fun i : ι => ∑ a : RPar.Hom E, (c i a) • (φ a).toLinearMap
  have lf := (linearIndependent_algHom_toLinearMap F C k).comp φ hφ
  have hn : ∀ i, LinearMap.ker (f i) ≠ ⊤ := by
    intro i h
    exact hc i E.val (Fintype.linearIndependent_iff.mp lf (c i)
      (LinearMap.ker_eq_top.mp h) E.val)
  obtain ⟨z,hz⟩ := Submodule.exists_forall_notMem_of_forall_ne_top _ hn
  refine ⟨z.val,fun a => ?_,fun i => ?_⟩
  · rw [mem_separableClosure_iff]
    exact IsSeparable.map _ a.injective ((mem_separableClosure_iff).mp z.property)
  have hf : f i z ≠ 0 := hz i
  simp only [f,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,AlgHom.toLinearMap_apply] at hf
  exact hf

lemma perm_h90 [Normal F k] [Infinite F] {ι : Type} [Finite ι]
    (C : (k ≃ₐ[F] k) → ι → k) (s : (k ≃ₐ[F] k) → ι → ι)
    (hn : ∀ g i, C g i ≠ 0)
    (hs : ∀ g i, C g i ∈ separableClosure F k)
    (hl : ∀ᶠ g in nhds (1 : k ≃ₐ[F] k), ∀ i, C g i = 1)
    (hc : ∀ g l i, C (g*l) i = C g i * g (C l (s g i))) :
    ∃ a : ι → kˣ, (∀ i, (a i).val ∈ separableClosure F k) ∧
      ∀ g i, (a i).val * C g i = g (a (s g i)).val := by
  obtain ⟨E,fd,fix⟩ := (krullTopology_mem_nhds_one_iff F k _).mp hl
  letI : Fintype (RPar.Hom E) := Fintype.ofFinite _
  obtain ⟨z,sz,hz⟩ := choose_sep E (fun i a => C (rep E a) i) (fun i a => hn _ _)
  let d := fun i => ∑ a : RPar.Hom E, C (rep E a) i * a z
  have dn (i) : d i ≠ 0 := hz i
  have dd (g : k ≃ₐ[F] k) i : d i = C g i * g (d (s g i)) := by
    unfold d
    rw [map_sum, Finset.mul_sum]
    symm
    apply Fintype.sum_equiv (relab E g)
    intro a
    have he : C (rep E (relab E g a)) i = C (g * rep E a) i := by
      let b := rep E (relab E g a)
      have e := hc b (b⁻¹ * (g * rep E a)) i
      rw [mul_inv_cancel_left,show C (b⁻¹ * (g * rep E a)) (s b i) = 1 from fix (rel_fix E g a) _,
        map_one,mul_one] at e
      exact e.symm
    rw [he,hc,map_mul,mul_assoc];rfl
  refine ⟨fun i => (Units.mk0 (d i) (dn i))⁻¹,fun i => ?_,fun g i => ?_⟩
  · exact inv_mem (sum_mem (fun a _ => mul_mem (hs _ _) (sz a)))
  change (d i)⁻¹ * C g i = g ((d (s g i))⁻¹)
  rw [dd g i,map_inv₀,mul_inv, mul_right_comm,inv_mul_cancel₀ (hn g i),one_mul]


abbrev RootsAct (r : ℕ) := TcV.X r ≃ₗ[ℤ] TcV.X r
variable {α β : (k ≃ₐ[F] k) →* RootsAct r}

def Positive (D : Finset (TcV.X r × TcV.X r)) (h a : TcV.X r) :=
  ∃ b, (a,b) ∈ D ∧ 0 < TcV.pair a h

lemma mem_simp (a : TcV.X r) : a ∈ IAN.SimpR D h ↔ Positive D h a ∧
    ∀ x, Positive D h x → ∀ y, Positive D h y → a ≠ x+y := by
  constructor
  · intro h'
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp h'
    simp only [PinHeight.chosen,Finset.mem_filter] at hab
    refine ⟨⟨b,hab.1⟩,?_⟩
    rintro x ⟨z,hz⟩ y ⟨w,hw⟩
    exact hab.2 (x,z) hz (y,w) hw
  rintro ⟨⟨b,hb⟩,hn⟩
  refine Finset.mem_image.mpr ⟨(a,b),?_,rfl⟩
  simp only [PinHeight.chosen,Finset.mem_filter]
  exact ⟨hb,fun x hx y hy => hn _ ⟨_,hx⟩ _ ⟨_,hy⟩⟩

lemma act_simple
    (hp : ∀ g,∀ x y : TcV.X r,TcV.pair (α g x) (β g y) = TcV.pair x y)
    (hd : ∀ g,∀ d ∈ D,(α g d.1,β g d.2) ∈ D)
    (hh : ∀ g,β g h = h)
    (g : k ≃ₐ[F] k) (a : TcV.X r) (ha : a ∈ IAN.SimpR D h) :
    α g a ∈ IAN.SimpR D h := by
  have pos (g : k ≃ₐ[F] k) (x) (hx : Positive D h x) : Positive D h (α g x) := by
    obtain ⟨b,hb,hp'⟩ := hx
    exact ⟨_,hd g _ hb,(by rwa [←hh g,hp])⟩
  obtain ⟨ha,hn⟩ := (mem_simp a).mp ha
  refine (mem_simp _).mpr ⟨pos _ _ ha,?_⟩
  intro x hx y hy he
  apply hn _ (pos g⁻¹ x hx) _ (pos g⁻¹ y hy)
  rw [←map_add,←he,←LinearEquiv.mul_apply,←map_mul,inv_mul_cancel,map_one];rfl

lemma edge (H : Shape G w D) {a} (ha : a ∈ IAN.SimpR D h) :
    ∃ i j, w i-w j = a ∧ ∃ x : G, mat x i j ≠ 0 := by
  obtain ⟨b,hb,_⟩ := IAN.pick ha
  obtain ⟨t,ht⟩ := ((H.2.2.2.2.2.2 a b).mp hb).1.2
  obtain ⟨i,j,hij,e⟩ := pinEntry ht
  refine ⟨i,j,e,?_⟩
  by_contra! hn
  apply hij
  apply lie_zero_coord (pinLie ht)
  intro x hx
  obtain ⟨b,rfl⟩ := m_all hx
  exact hn b

lemma clean_scal [Normal F k] (p : ℕ) [Fact p.Prime] [CharP k p] (H : Shape G w D)
    (hi : Integral G) {t} {z : G} (ht : Scales w z t) (hz : Clean F z)
    (a) (ha : a ∈ IAN.SimpR D h) : Val t a ∈ separableClosure F k := by
  obtain ⟨i,j,rfl,x,hx⟩ := edge H ha
  obtain ⟨l,hl⟩ := (eventually_sep p F (mat x)).exists
  obtain ⟨y,hy⟩ := m_all (hi.map (iterateFrobenius k p l) _ (m_pt x))
  have sy : sep F (mat y) := by rw [hy];exact hl
  have hn : mat y i j ≠ 0 := by
    rw [hy]
    exact (map_ne_zero (iterateFrobenius k p l)).mpr hx
  have hp := hz y sy i j
  rw [ht] at hp
  have h' := div_mem hp (sy i j)
  rwa [mul_div_cancel_right₀ _ hn] at h'


lemma scaled_ga (hw : ∀ g i, w (σ g i) = α g (w i))
    (g : k ≃ₐ[F] k) {t} {z : G} (ht : Scales w z t) (x : G) (i j) :
    mat (ac L g z * x * (ac L g z)⁻¹) i j =
      g (Val t (α g⁻¹ (w i - w j))) * mat x i j := by
  obtain ⟨y,rfl⟩ := act_onto L g x
  rw [←map_inv,←map_mul,←map_mul,act_m,act_m,ga_apply,ga_apply,ht,map_mul,hw,hw,map_sub]

lemma coc_value {t : (k ≃ₐ[F] k) → G} {b : (k ≃ₐ[F] k) → Fin r → kˣ}
    (H : Shape G w D) (hw : ∀ g i, w (σ g i) = α g (w i)) (hc : Coc L t)
    (hb : ∀ g, Scales w (t g) (b g)) (g l : k ≃ₐ[F] k) (a) (ha : a ∈ IAN.SimpR D h) :
    Val (b (g*l)) a = Val (b g) a * g (Val (b l) (α g⁻¹ a)) := by
  obtain ⟨i,j,rfl,x,hx⟩ := edge H ha
  have he := congrArg (fun u => mat u i j) (hc g l x)
  rw [show t g * ac L g (t l) * x * (t g * ac L g (t l))⁻¹ =
    t g * (ac L g (t l) * x * (ac L g (t l))⁻¹) * (t g)⁻¹ by group,
    hb,hb,scaled_ga L hw g (hb l),←mul_assoc] at he
  exact mul_right_cancel₀ hx he

lemma many_agree [IsAlgClosed k] (H : Shape G w D) (hr : Reg D h)
    (hw : ∀ g i, w (σ g i) = α g (w i)) (g : k ≃ₐ[F] k)
    {s t} {q z : G} (hs : Scales w q s) (ht : Scales w z t)
    (hch : ∀ a ∈ IAN.SimpR D h, Val s a * Val t a = g (Val s (α g⁻¹ a))) :
    Agree (q*z) (ac L g q) := by
  let P (a : TcV.X r) := Val s a * Val t a = g (Val s (α g⁻¹ a))
  have hz : P 0 := by simp only [P,map_zero,val_0,one_mul,map_one]
  have hd : ∀ a b, P a → P b → P (a-b) := by
    intro a b ha hb
    unfold P at *
    rw [map_sub,val_sub,val_sub,val_sub,map_div₀,div_mul_div_comm,ha,hb]
  intro x
  apply m_inj
  ext i j
  rw [show q*z*x*(q*z)⁻¹=q*(z*x*z⁻¹)*q⁻¹ by group,hs,ht,scaled_ga L hw g hs,←mul_assoc]
  by_cases hne : mat x i j = 0
  · simp [hne]
  rw [show Val s (w i-w j)*Val t (w i-w j) = _ from all_scal H hr hz hd hch x i j hne]

lemma trivial_one {z : (k ≃ₐ[F] k) → G} (hc : Coc L z) : Agree (z 1) 1 := by
  intro x
  have h1 := hc 1 1 x
  rw [one_mul,act_one] at h1
  have e := congrArg (fun u => (z 1)⁻¹ * u * z 1) h1
  group at e
  simpa using e.symm

lemma sc_near {t : (k ≃ₐ[F] k) → G} {b : (k ≃ₐ[F] k) → Fin r → kˣ}
    (H : Shape G w D) (hc : Coc L t) (hb : ∀ g, Scales w (t g) (b g))
    (hl : ∀ᶠ g in nhds (1 : k ≃ₐ[F] k), t g = t 1) :
    ∀ᶠ g in nhds (1 : k ≃ₐ[F] k), ∀ a : ↥(IAN.SimpR D h), Val (b g) a = 1 := by
  filter_upwards [hl] with g hg
  rintro ⟨a,ha⟩
  obtain ⟨i,j,rfl,x,hx⟩ := edge H ha
  have e := hb g x i j
  rw [hg,trivial_one L hc x,one_mul,inv_one,mul_one] at e
  exact mul_right_cancel₀ hx (e.symm.trans (one_mul _).symm)


abbrev Definable (F : Type) [Field F] [Algebra F k] (q : G) :=
  RootOver.PolyK (separableClosure F k).toSubfield (G:=G) (H:=G) (MulAut.conj q)
def Both (F : Type) [Field F] [Algebra F k] (q : G) := Definable F q ∧ Definable F q⁻¹

lemma def_mul {a b : G} (ha : Definable F a) (hb : Definable F b) :
    Definable F (a*b) := by
  have e : (⇑(MulAut.conj (a*b))) = fun x => MulAut.conj a (MulAut.conj b x) := by
    funext x;rw [map_mul];rfl
  unfold Definable
  rw [e]
  exact ha.comp hb
lemma both_mul {a b : G} (ha : Both F a) (hb : Both F b) : Both F (a*b) := by
  refine ⟨def_mul ha.1 hb.1,?_⟩
  rw [show (a*b)⁻¹ = b⁻¹*a⁻¹ by group]
  exact def_mul hb.2 ha.2
lemma both_sep {a : G} (ha : sep F (mat a)) : Both F a :=
  ⟨RootOver.PolyK.conj a.val ha (fun _ => rfl),
    RootOver.PolyK.conj a⁻¹.val (sep_ginv ha) (fun _ => rfl)⟩

lemma def_scal {t} {a : G} (ht : Scales w a t) (hm : Small F w t G) :
    Definable F a := by
  rintro ⟨b,i,j⟩
  let K := (separableClosure F k).toSubfield
  obtain ⟨c,hc⟩ : ∃ c : K, ∀ z : G, mat (a*z*a⁻¹) i j = c.val * mat z i j := by
    by_cases h : ∃ z : G, mat z i j ≠ 0
    · obtain ⟨z,hz⟩ := h
      exact ⟨⟨_,hm z i j hz⟩,fun y => ht y i j⟩
    push Not at h
    exact ⟨0,fun z => by rw [h,h,mul_zero]⟩
  let Q : MvPolynomial (Orbit4.Idx n) K := MvPolynomial.C c * MvPolynomial.X (b,i,j)
  refine ⟨MvPolynomial.map K.subtype Q,fun d => ?_,fun x => ?_⟩
  · rw [MvPolynomial.coeff_map];exact Subtype.property _
  simp only [Q,map_mul,MvPolynomial.map_C,MvPolynomial.map_X,MvPolynomial.eval_C,
    MvPolynomial.eval_X]
  cases b
  · change c.val * mat x⁻¹ i j = mat (a*x*a⁻¹)⁻¹ i j
    rw [show (a*x*a⁻¹)⁻¹ = a*x⁻¹*a⁻¹ by group,hc]
  exact (hc x).symm

lemma both_scal {t} {a : G} (ht : Scales w a t) (hm : Small F w t G) : Both F a := by
  let s := fun i => (t i)⁻¹
  have he (x) : Val s x = (Val t x)⁻¹ := by
    simp [Val,s,TcV.ev,Finset.prod_inv_distrib]
  refine ⟨def_scal ht hm,def_scal (w:=w) (t:=s) ?_ ?_⟩
  · intro z i j
    have h' := ht (a⁻¹*z*(a⁻¹)⁻¹) i j
    rw [show a*(a⁻¹*z*(a⁻¹)⁻¹)*a⁻¹=z by group] at h'
    rw [he,h',inv_mul_cancel_left₀ (val_nz _ _)]
  intro z i j hne
  rw [he];exact inv_mem (hm z i j hne)


set_option maxHeartbeats 1700000 in
lemma tor_solution [Normal F k] [Infinite F] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (H : Shape G w D) (hr : Reg D h) (hi : Integral G)
    (hw : ∀ g i, w (σ g i) = α g (w i))
    (hs : ∀ g a, a ∈ IAN.SimpR D h → α g a ∈ IAN.SimpR D h)
    {t : (k ≃ₐ[F] k) → G} (ht : ∀ g, Diag (t g)) (hsc : ∀ g, Clean F (t g))
    (hl : ∀ᶠ g in nhds (1 : k ≃ₐ[F] k), t g = t 1) (hc : Coc L t) :
    ∃ q : G, Diag q ∧ Clean F q ∧ Both F q ∧
      ∀ g, Agree (q*t g) (ac L g q) := by
  choose b hb using fun g => scales_rep H (ht g)
  let I := ↥(IAN.SimpR D h)
  let C := fun g (i : I) => Val (b g) i.val
  let s : (k ≃ₐ[F] k) → I → I := fun g i => ⟨_,hs g⁻¹ i.val i.property⟩
  obtain ⟨a,sa,ea⟩ := perm_h90 C s (fun _ _ => val_nz _ _)
    (fun g i => clean_scal p H hi (hb g) (hsc g) _ i.property)
    (sc_near L H hc hb hl)
    (fun g l i => coc_value L H hw hc hb g l _ i.property)
  obtain ⟨y,hy⟩ := IAN.scale (G:=G) (w:=w) (D:=D) (v:=h) H hr a
  obtain ⟨q,hq⟩ := m_all (show TcV.T w y ∈ pts G from H.2.2.2.2.1 y)
  have he (i : I) : Val y i.val = (a i).val := congrArg Units.val (hy i)
  have hsmall : Small F w y G :=
    small_of_simple H hr fun x hx => by rw [he (⟨x,hx⟩ : I)];exact sa _
  have hq' := scal_eq hq
  refine ⟨q,?_,clean_small hq' hsmall,both_scal hq' hsmall,fun g => ?_⟩
  · unfold Diag;rw [hq];exact fun _ _ ne => Matrix.diagonal_apply_ne _ ne
  apply many_agree L H hr hw g hq' (hb g)
  intro x hx
  let i : I := ⟨x,hx⟩
  change Val y i.val * C g i = g (Val y (s g i).val)
  rw [he,he,ea]

include L in
lemma split_near [Infinite k] {u t z : (k ≃ₐ[F] k) → G}
    (hl : ∀ᶠ g in nhds (1 : k ≃ₐ[F] k), z g = z 1)
    (he : ∀ g, z g = u g * t g) (hu : ∀ g, deep v 1 (mat (u g))) (ht : ∀ g, Diag (t g)) :
    ∀ᶠ g in nhds (1 : k ≃ₐ[F] k), u g = u 1 ∧ t g = t 1 := by
  filter_upwards [hl] with g hg
  rw [he,he] at hg
  have e := (rad_inj L.co (hu g) (hu 1) (ht g) (ht 1) (by rw [hg];intro;rfl)).1
  rw [e] at hg
  exact ⟨e,mul_left_cancel hg⟩


section Descent
variable {m : ℤ}
lemma sep_powers [Normal F k] (p : ℕ) [Fact p.Prime] [CharP k p] (x : k) :
    ∀ᶠ l in atTop, iterateFrobenius k p l x ∈ separableClosure F k := by
  have hs := eventually_sep p F (Matrix.of (fun _ _ : Fin 1 => x))
  exact hs.mono fun _ h => h 0 0

lemma weights [Normal F k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (E : IntermediateField F k) [Fintype (RPar.Hom E)] (hm : 0 < m) :
    ∃ c : RPar.Hom E → k, ∑ a, c a = 1 ∧
      (∀ g : k ≃ₐ[F] k, ∀ a, g (c a) = c (relab E g a)) ∧
      ∀ a, ∃ b : kˣ, b.val ∈ separableClosure F k ∧ (b ^ m : kˣ).val = c a := by
  obtain ⟨z,hz⟩ := trace_ne E
  let t := ∑ a : RPar.Hom E, a z
  let d (a : RPar.Hom E) := a z / t
  have sc : ∑ a, d a = 1 := by unfold d; rw [← Finset.sum_div]; exact div_self hz
  have mapc (g : k ≃ₐ[F] k) (a : RPar.Hom E) : g (d a) = d (relab E g a) := by
    have gt : g t = t := by
      unfold t; rw [map_sum]
      exact Fintype.sum_equiv (relab E g) _ _ fun _ => rfl
    unfold d; rw [map_div₀,gt]; rfl
  have nz : z ≠ 0 := fun h => hz (by simp [h])
  choose b hb using fun a => IsAlgClosed.exists_pow_nat_eq (d a) (by omega : 0 < m.toNat)
  obtain ⟨l,hl⟩ := (eventually_all.mpr fun a => sep_powers (F:=F) p (b a)).exists
  let φ := iterateFrobenius k p l
  refine ⟨fun a => φ (d a),?_,?_,?_⟩
  · rw [←map_sum,sc,map_one]
  · intro g a
    simp only [φ]; rw [iterateFrobenius_def,iterateFrobenius_def,map_pow,mapc]
  intro a
  have hn : b a ≠ 0 := by
    intro e
    have h := hb a
    rw [e,zero_pow (by omega : m.toNat ≠ 0)] at h
    exact div_ne_zero ((map_ne_zero a).mpr nz) hz h.symm
  let u := Units.mk0 (φ (b a)) ((map_ne_zero φ).mpr hn)
  refine ⟨u,hl a,?_⟩
  rw [← Int.toNat_of_nonneg hm.le,zpow_natCast,Units.val_pow_eq_pow_val]
  change (φ (b a)) ^ _ = _
  rw [←map_pow,hb]

lemma pt_sep {t : kˣ} (ht : t.val ∈ separableClosure F k) (v : Fin n → ℤ) :
    sep F (pt v t) := by
  intro i j
  by_cases e : i = j
  · subst j;rw [pt,diagonal_apply_eq,Units.val_zpow_eq_zpow_val]
    cases v i with
    | ofNat n => rw [Int.ofNat_eq_natCast,zpow_natCast];exact pow_mem ht _
    | negSucc n => rw [zpow_negSucc];exact inv_mem (pow_mem ht _)
  rw [pt,diagonal_apply_ne _ e]
  exact zero_mem _

lemma lift_sum (hm : 0 < m) {ι : Type} (s : Finset ι) (A : ι → M k n)
    (hh : ∀ a, ∃ y : G, sep F (mat y) ∧ deep v m (mat y) ∧ layer v m (mat y) = A a) :
    ∃ y : G, sep F (mat y) ∧ deep v m (mat y) ∧ layer v m (mat y) = ∑ a ∈ s, A a := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨1,sep.one F,deep_one,layer_one hm⟩
  | @insert a s hn ih =>
    obtain ⟨x,hx,dx,ex⟩ := hh a
    obtain ⟨y,hy,dy,ey⟩ := ih
    refine ⟨x*y,hx.mul hy,(dx.prod dy hm).1,?_⟩
    rw [m_mul,(dx.prod dy hm).2,ex,ey,Finset.sum_insert hn]


lemma ac_near [Normal F k] (a : G) :
    ∀ᶠ g in nhds (1 : k ≃ₐ[F] k), ac L g a = a := by
  have he (i j : Fin n) : ∀ᶠ g : k ≃ₐ[F] k in nhds 1, g (mat a i j) = mat a i j :=
    (stabilizer_isOpen_of_isIntegral (K := F) (mat a i j)).mem_nhds (Subgroup.one_mem _)
  filter_upwards [L.op.mem_nhds (Subgroup.one_mem _),
    eventually_all.mpr fun i => eventually_all.mpr (he i)] with g hg h'
  have heq : σ g = 1 := hg
  apply m_inj
  rw [act_m]
  ext i j;simpa [ga_apply,heq] using h' i j

variable {z : (k ≃ₐ[F] k) → G}
def law (L : Frame σ (pts G) v) (z : (k ≃ₐ[F] k) → G) :=
  ∀ g l, z (g*l) = z g * ac L g (z l)
def alter (L : Frame σ (pts G) v) (a : G) (z : (k ≃ₐ[F] k) → G) (g : k ≃ₐ[F] k) :=
  a * z g * (ac L g a)⁻¹

lemma law_alter (a : G) (hc : law L z) : law L (alter L a z) := by
  intro g l;unfold alter;rw [hc,act_mul,map_mul,map_mul,map_inv];group

set_option maxHeartbeats 1500000 in
lemma corr [Normal F k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (hm : 0 < m) (hc : law L z)
    (hl : ∀ᶠ g in nhds (1 : k ≃ₐ[F] k), z g = 1)
    (hs : ∀ g, sep F (mat (z g))) (hd : ∀ g, deep v m (mat (z g))) :
    ∃ b : G, sep F (mat b) ∧ ∀ g, deep v (m+1) (mat (alter L b z g)) := by
  obtain ⟨E,fd,fix⟩ := (krullTopology_mem_nhds_one_iff F k _).mp hl
  letI : Fintype (RPar.Hom E) := Fintype.ofFinite _
  obtain ⟨c,sc,mapc,hw⟩ := weights p E hm
  let Y := fun a => layer v m (mat (z (rep E a)))
  let B := ∑ a, c a • Y a
  have lift (a) : ∃ y : G, sep F (mat y) ∧ deep v m (mat y) ∧ layer v m (mat y) = c a • Y a := by
    obtain ⟨t,st,et⟩ := hw a
    obtain ⟨b,hb⟩ := m_all (L.co t)
    have sb : sep F (mat b) := by rw [hb];exact pt_sep st v
    refine ⟨b * z (rep E a) * b⁻¹,clean_of_sep sb _ (hs _),?_⟩
    rw [m_conj,hb,←et]
    exact (hd _).scale t
  obtain ⟨y,sy,dy,ey⟩ := lift_sum hm Finset.univ _ lift
  refine ⟨y⁻¹,sep_ginv sy,fun g => ?_⟩
  have ee : ga σ g B + layer v m (mat (z g)) = B := by
    unfold B
    rw [map_sum]
    have sc' : ∑ a, g (c a) = 1 := by rw [← map_sum,sc,map_one]
    conv_lhs =>
      rhs; rw [← one_smul k (layer _ _ _),← sc',Finset.sum_smul]
    rw [← Finset.sum_add_distrib]
    apply Fintype.sum_equiv (relab E g)
    intro a
    rw [ga_smul,←smul_add,mapc,add_comm]
    unfold Y
    have ef : z (g * rep E a) = z (rep E (relab E g a)) := by
      let b := rep E (relab E g a)
      have e := hc b (b⁻¹ * (g * rep E a))
      rw [mul_inv_cancel_left,show z (b⁻¹ * (g * rep E a)) = 1 from fix (rel_fix E g a),
        map_one,mul_one] at e
      exact e
    rw [←ef,hc,m_mul,act_m,ga_layer L.deg,
      ((hd g).prod (ga_deep L.deg g (hd (rep E a))) hm).2]
  unfold alter
  rw [map_inv,inv_inv,m_mul,m_mul,m_inv,act_m]
  obtain ⟨d₁,h₁⟩ := (dy.inv hm).prod (hd g) hm
  obtain ⟨d₂,h₂⟩ := d₁.prod (ga_deep L.deg g dy) hm
  apply d₂.zero hm
  rw [h₂,h₁,dy.lyInv hm,←ga_layer L.deg,ey]
  change -B + _ + ga σ g B = 0
  rw [add_assoc,add_comm _ (ga σ g B),ee,neg_add_cancel]


lemma kill_rad [Normal F k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (hc : law L z) (hl : ∀ᶠ g in nhds (1 : k ≃ₐ[F] k), z g = 1)
    (hs : ∀ g, sep F (mat (z g))) (hd : ∀ g, deep v 1 (mat (z g))) :
    ∃ b : G, sep F (mat b) ∧ ∀ g, b*z g = ac L g b := by
  have sol (l : ℕ) : ∃ a : G, sep F (mat a) ∧ ∀ g, deep v (1+l) (mat (alter L a z g)) := by
    induction l with
    | zero =>
      refine ⟨1,sep.one F,fun g => ?_⟩
      simpa [alter] using hd g
    | succ l ih =>
      obtain ⟨a,sa,ha⟩ := ih
      have lo : ∀ᶠ g in nhds (1 : k ≃ₐ[F] k), alter L a z g = 1 := by
        filter_upwards [hl,ac_near L a] with g hg ea
        simp [alter,hg,ea]
      have sa' (g) : sep F (mat (alter L a z g)) :=
        (sa.mul (hs _)).mul (sep_ginv (sep_ac L g a sa))
      obtain ⟨b,sb,hb⟩ := corr L p (by omega : 0 < 1+(l:ℤ)) (law_alter L a hc) lo sa' ha
      refine ⟨b*a,sb.mul sa,fun g => ?_⟩
      rw [Nat.cast_succ,←add_assoc,show alter L (b*a) z g = alter L b (alter L a z) g by
        unfold alter;rw [map_mul];group]
      exact hb g
  obtain ⟨N,hN⟩ := depth_bound v
  obtain ⟨a,sa,ha⟩ := sol N.toNat
  refine ⟨a,sa,fun g => ?_⟩
  apply mul_inv_eq_one.mp
  apply m_inj
  ext i j
  have := hN i j
  exact (ha g).entry (by omega)

lemma kill_B [Normal F k] [Infinite F] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (H : Shape G w D) (hr : Reg D h) (hi : Integral G)
    (hw : ∀ g i, w (σ g i) = α g (w i))
    (hs : ∀ g a, a ∈ IAN.SimpR D h → α g a ∈ IAN.SimpR D h)
    (L : Frame σ (pts G) (degree w h))
    (hc : Coc L z) (hl : ∀ᶠ g in nhds (1 : k ≃ₐ[F] k), z g = z 1)
    (hsz : ∀ g, Clean F (z g)) (hz : ∀ g, High (degree w h) 0 (mat (z g))) :
    ∃ b : G, Both F b ∧ ∀ g, Agree (b*z g) (ac L g b) := by
  choose u t du dt he su st using fun g => splitB H hr L (z g) (hz g) (hsz g)
  obtain ⟨ct,cu⟩ := diag_coc L hc he du dt
  have lc := split_near L hl he du dt
  obtain ⟨q,dq,sq,bq,eq⟩ := tor_solution L p H hr hi hw hs dt st
    (lc.mono fun _ h => h.2) ct
  let j := fun g => q*u g*q⁻¹
  have cj : law L j := by
    intro g l
    have e := eq g (ac L g (u l))
    unfold j
    rw [cu,map_mul,map_mul,map_inv,←e]
    group
  have lj : ∀ᶠ g in nhds (1 : k ≃ₐ[F] k), j g = 1 := by
    have e : j 1 = 1 := by
      have hh := cj 1 1
      rw [one_mul,act_one] at hh
      exact mul_left_cancel (show j 1 * j 1 = j 1 * 1 by rw [←hh,mul_one])
    filter_upwards [lc] with g hg
    exact (show j g = j 1 by unfold j; rw [hg.1]).trans e
  obtain ⟨a,sa,ea⟩ := kill_rad L p cj lj (fun g => sq _ (su g)) (fun g => deep_conj (du g) dq)
  refine ⟨a*q,both_mul (both_sep sa) bq,fun g x => ?_⟩
  rw [he,map_mul,←ea,show a*q*(u g*t g) = a*j g*(q*t g) by unfold j;group]
  have em (b c : G) : (b*c)*x*(b*c)⁻¹ = b*(c*x*c⁻¹)*b⁻¹ := by group
  rw [em,em (a*j g) (ac L g q),eq g x]
end Descent


variable {d : (k ≃ₐ[F] k) → G}
def twist (L : Frame σ (pts G) v) (d : (k ≃ₐ[F] k) → G) (g : k ≃ₐ[F] k) (x : G) :=
  d g * ac L g x * (d g)⁻¹

lemma twisted_coc (hc : ∀ g l x, twist L d (g*l) x = twist L d g (twist L d l x)) :
    Coc L d := by
  intro g l x
  obtain ⟨y,rfl⟩ := act_onto L (g*l) x
  have he := hc g l y
  unfold twist at he
  rw [he,map_mul,map_mul,map_inv,act_mul]
  group

lemma twisted_clean (hs : ∀ g x, sep F (mat x) → sep F (mat (twist L d g x))) :
    ∀ g, Clean F (d g) := by
  intro g x hx
  have h := hs g _ (sep_ac L g⁻¹ x hx)
  unfold twist at h
  rwa [←act_mul,mul_inv_cancel,act_one] at h

lemma twist_change (c : G) (g : k ≃ₐ[F] k) (x : G) :
    twist L (alter L c⁻¹ d) g x = c⁻¹ * twist L d g (c*x*c⁻¹) * c := by
  unfold twist alter
  rw [map_mul,map_mul,map_inv];group

lemma shifted [Normal F k] [Infinite F] [IsAlgClosed k]
    (H : Shape G w D) (c : G) (sc : sep F (mat c))
    (hc : ∀ g l x, twist L d (g*l) x = twist L d g (twist L d l x))
    (hs : ∀ g x, sep F (mat x) → sep F (mat (twist L d g x)))
    (hl : IsLocallyConstant d)
    (hp : ∀ g x, High v 0 (mat (c⁻¹*x*c)) → High v 0 (mat (c⁻¹*twist L d g x*c))) :
    let z := alter L c⁻¹ d
    Coc L z ∧ (∀ᶠ g in nhds (1 : k ≃ₐ[F] k), z g = z 1) ∧
      (∀ g, Clean F (z g)) ∧ ∀ g, High v 0 (mat (z g)) := by
  dsimp only
  refine ⟨twisted_coc L ?_,?_,?_,?_⟩
  · intro g l x
    rw [twist_change,twist_change,twist_change,hc,←mul_assoc c (c⁻¹ * _), mul_inv_cancel_left, mul_inv_cancel_right]
  · filter_upwards [ac_near L c⁻¹,hl.eventually_eq 1] with g hg he
    unfold alter; rw [hg,he,act_one]
  · intro g
    exact clean_mul (clean_mul (clean_of_sep (sep_ginv sc)) (twisted_clean L hs g))
      (clean_of_sep (sep_ginv (sep_ac L g _ (sep_ginv sc))))
  intro g
  apply normalP (gd G) H.irr H.closed L.co (m_pt _)
  intro y hy hhy
  obtain ⟨x,rfl⟩ := m_all hy
  obtain ⟨a,rfl⟩ := act_onto L g x
  have ha : High v 0 (mat a) := by
    rw [act_m] at hhy
    intro i j hij
    apply g.injective
    rw [map_zero,←ga_idx (σ:=σ)]
    exact hhy _ _ (by rwa [L.deg,L.deg])
  rw [←m_conj]
  change High v 0 (mat (twist L (alter L c⁻¹ d) g a))
  rw [twist_change]
  exact hp g _ (by rwa [←mul_assoc c⁻¹ (c*a),inv_mul_cancel_left,inv_mul_cancel_right])

lemma unshift (c b : G)
    (ha : ∀ g, Agree (b * alter L c⁻¹ d g) (ac L g b)) (g : k ≃ₐ[F] k) (x : G) :
    (b*c⁻¹) * twist L d g x * (b*c⁻¹)⁻¹ = ac L g ((b*c⁻¹)*x*(b*c⁻¹)⁻¹) := by
  have hh := ha g (ac L g (c⁻¹*x*c))
  unfold alter at hh
  rw [map_mul,map_mul,map_inv] at hh
  rw [map_mul,map_inv,map_mul,map_mul,map_inv]
  unfold twist
  group at hh ⊢
  exact hh


end
end RBU
open RBU

set_option maxHeartbeats 8200000 in

theorem Conjectures.LanglandsBridges.V4RationalBorelInnerUntwisting : (by
  classical
  exact
    ∀ (p m:ℕ) [Fact p.Prime] (F:Type) [Field F]
      [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F],
    let B:=AlgebraicClosure F
    let Γ:=B ≃ₐ[F] B
    let M:=fun (R:Type) (s:ℕ)=>Matrix (Fin s) (Fin s) R
    let Z:=fun s:ℕ=>Bool × Fin s × Fin s
    let coord:=fun {R:Type} {s:ℕ} (a b:M R s) (i:Z s) =>
      if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
    let pt:=fun {s:ℕ} (x:(M B s)ˣ)=>coord x.val x.inv
    ∀ (H:Subgroup (M B m)ˣ),
    let van:=fun f:MvPolynomial (Z m) B=>∀ x∈H,MvPolynomial.eval (pt x) f=0
    (∀ x:(M B m)ˣ,(∀ f,van f→MvPolynomial.eval (pt x) f=0)→x∈H) →
    (∀ f g,van (f*g)→van f∨van g) →
    (∀ N:Subgroup H,N.Normal→(∀ x∈N,(x.val.val-1)^m=0)→N=⊥) →
    (∀ f,van f→f∈Ideal.span {q | van q ∧ ∃ a:MvPolynomial (Z m) F,
      MvPolynomial.map (algebraMap F B) a=q}) →
    ∀ r:ℕ,
    let J:=Fin r
    let X:=J→ ℤ
    let pair:=fun a b:X=>∑ i,a i * b i
    ∀ (D:Finset (X × X)),
    (∀ d∈D,pair d.1 d.2=2) →
    (∀ d∈D,∀ e∈D,(d.1=e.1 ∨ d.2=e.2) → d=e) →
    (∀ d∈D,∀ e∈D,
      (e.1 - pair e.1 d.2 • d.1,e.2 - pair d.1 e.2 • d.2)∈D) →
    (∀ d∈D,∀ e∈D,e.1 ≠ (2:ℤ) • d.1 ∧ e.2 ≠ (2:ℤ) • d.2) →
    let ev:=fun {R:Type} [Field R] (t:J→ Rˣ) (x:X)=>∏ i,t i ^ x i
    let T:=fun {R:Type} [Field R] {s:ℕ} (w:Fin s→ X) (t:J→ Rˣ) =>
      Matrix.diagonal fun i=>(ev t (w i)).val
    let pin:=fun {R:Type} [Field R] {s:ℕ} (H:Subgroup (M R s)ˣ) (m:Fin s→ X) a (t:M R s)=>t≠0 ∧
      (∀ i j,t i j≠0→ m i - m j=a) ∧
      ∀ f:MvPolynomial (Z s) R,(∀ x∈H,MvPolynomial.eval (coord x.val x.inv) f=0) →
        (MvPolynomial.eval₂ (Polynomial.C:R →+* Polynomial R)
          (fun i=>Polynomial.C (coord (1:M R s) 1 i) +
          (Polynomial.X:Polynomial R) * Polynomial.C (coord t (-t) i)) f).coeff 1=0
    let model:=fun {R:Type} [Field R] {s:ℕ} (G:Subgroup (M R s)ˣ)
        (w:Fin s→ X) (D:Finset (X × X)) =>
      let van:=fun f:MvPolynomial (Z s) R =>
        ∀ g∈G,MvPolynomial.eval (coord g.val g.inv) f=0
      let root:=fun a:X=>a≠0∧∃ A,pin G w a A
      (∀ f h,van (f*h)→ van f∨van h) ∧
      (∀ g:(M R s)ˣ,(∀ f,van f→ MvPolynomial.eval (coord g.val g.inv) f=0)→ g∈G) ∧
      (∀ N:Subgroup G,N.Normal→ (∀ g∈N,(g.val.val-1)^s=0)→ N=⊥) ∧
      (∀ a:X,∃ e:Fin s→ ℤ,∀ j,a j=∑ i,e i * w i j) ∧
      (∀ t:(J→ Rˣ),∃ g∈G,g.val=T w t) ∧
      (∀ g∈G,(∀ t:(J→ Rˣ),Commute g.val (T w t))→ ∃ t,g.val=T w t) ∧
      (∀ a b:X,(a,b)∈D↔(root a∧pair a b=2 ∧
        ∃ g∈G,∀ t:(J→ Rˣ),g.val * T w t * g.inv =
          T w (fun i=>t i / ev t a ^ b i)))
    ∀ (h:X) (α β:Γ →* (X ≃ₗ[ℤ] X)),
    (∀ d∈D,pair d.1 h≠0) →
    (∀ g:Γ,∀ x y:X,pair (α g x) (β g y)=pair x y) →
    (∀ g:Γ,∀ d∈D,(α g d.1,β g d.2)∈D) →
    (∀ g:Γ,β g h=h) →
    Set.Finite (Set.range α) ∧ IsOpen (α.ker:Set Γ) →
    let pos:=D.filter fun d=>0 < pair d.1 h
    let simple:=fun d:X × X=>d∈pos∧∀ a∈pos,∀ b∈pos,d.1≠a.1 + b.1
    ∀ (n:ℕ) (w:Fin n→X) (G:Subgroup (M B n)ˣ) (σ:Γ →* Equiv.Perm (Fin n)),
    0 < n → model G w D →
    (∃ S:Set (MvPolynomial (Z n) ℤ),∀ x,x∈G↔
      ∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom B) (pt x) f=0) →
    (∀ g i,w (σ g i)=α g (w i)) → (∀ g,σ g=1↔α g=1) →
    (∀ g,∀ x∈G,∃ y∈G,∀ i j,y.val (σ g i) (σ g j)=x.val i j) →
    (∀ d,simple d→∀ t,pin G w d.1 t→∀ g,α g d.1=d.1→∀ i j,t (σ g i) (σ g j)=t i j) →
    let poly:=fun {u v:ℕ} {A:Subgroup (M B u)ˣ} {C:Subgroup (M B v)ˣ} (e:A ≃* C)=>
      ∀ i:Z v,∃ f:MvPolynomial (Z u) B,(∀ j,IsSeparable F (f.coeff j)) ∧
        ∀ x:A,MvPolynomial.eval (pt x.val) f=pt (e x).val i
    ∀ (e:H ≃* G) (d:Γ→G),
    let tw:=fun (g:Γ) (x:M B n)=>(d g).val.val *
      (Matrix.of fun i j=>g (x (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv
    poly e → poly e.symm → IsLocallyConstant d →
    (∀ g,∀ x:H,∃ y:H,(∀ i j,y.val.val i j=g (x.val.val i j)) ∧
      (e y).val.val=tw g (e x).val.val) →
    (∀ g x,x∈G→(∀ i j,IsSeparable F (x.val i j))→∀ i j,IsSeparable F (tw g x.val i j)) →
    (∀ g k x,x∈G→tw (g*k) x.val=tw g (tw k x.val))
    → let deg:=fun i=>pair (w i) h
    let flag:=fun (c:G) (x:M B n)=>∀ i j,deg i < deg j → (c.val.inv*x*c.val) i j=0
    (∃ c:G,(∀ i j,IsSeparable F (c.val.val i j)) ∧
      ∀ g:Γ,∀ x∈G,flag c x.val ↔ flag c (tw g x.val)) →
    ∃ z:G,let j:=e.trans (MulAut.conj z)
    poly j ∧ poly j.symm ∧
    ∀ g:Γ,∀ x:H,∃ y:H,(∀ i k,y.val.val i k=g (x.val.val i k)) ∧
      ∀ i k,(j y).val.val (σ g i) (σ g k)=g ((j x).val.val i k)) := by
  classical
  intro p m hp F _ _ _ B Γ M Z coord pt H van _ _ _ _ r J X pair D
  intro _ _ _ _ ev T pin model h α β hr hpair hd hfix ho pos simple
  intro n w G σ _ hm hi hw he hpmt _ poly e d tw hpol hpi hl heq hs hc deg flag hf
  letI : CharP F p := CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F) p hp.out.ne_zero
  letI : CharP B p := CharP.of_ringHom_of_ne_zero (algebraMap F B) p hp.out.ne_zero
  have : Infinite (RatFunc (ZMod p)) := Infinite.of_injective _ (RatFunc.algebraMap_injective (ZMod p))
  letI : Infinite F := Infinite.of_injective _ (algebraMap (RatFunc (ZMod p)) F).injective
  have HG : RPar.Roots.Shape G w D := hm
  have ig : RPar.Roots.Integral G := hi
  have ha : RPar.Roots.Acts σ β w D h := RPar.Roots.actions (α:=α) hpair hd hfix hw
  have L := RPar.Roots.buildFrame HG ig ha hfix (α:=α) ho.2 he hpmt
  have mt (g : Γ) (z : G) : mat (twist L d g z) = tw g (mat z) := by
    unfold twist
    rw [m_mul,m_mul,act_m,RPar.Roots.act_eq]
    rfl
  have coh (g l : Γ) (x : G) : twist L d (g*l) x = twist L d g (twist L d l x) := by
    apply m_inj
    rw [mt,mt,mt];exact hc g l x.val x.property
  have sepTw (g : Γ) (x : G) (hx : RPar.sep F (mat x)) :
      RPar.sep F (mat (twist L d g x)) := by
    rw [mt]
    exact hs g x.val x.property hx
  obtain ⟨c,sc,fc⟩ := hf
  have par (g : Γ) (x : G) (hx : LiuWeyl.WN.High deg 0 (mat (c⁻¹*x*c))) :
      LiuWeyl.WN.High deg 0 (mat (c⁻¹*twist L d g x*c)) := by
    rw [m_mul,m_mul,mt,RPar.Roots.high_iff]
    exact (fc g x.val x.property).mp ((RPar.Roots.high_iff _ _).mp hx)
  obtain ⟨cc,lc,ss,hh⟩ := shifted L HG c sc coh sepTw hl par
  obtain ⟨b,sb,hb⟩ := kill_B p HG hr ig hw (act_simple hpair hd hfix) L cc lc ss hh
  have gu := unshift L c b hb
  have both := both_mul sb (both_sep (sep_ginv (z:=c) (F:=F) sc))
  refine ⟨b*c⁻¹,?_,?_,?_⟩
  · have pe : RootOver.PolyK (separableClosure F B).toSubfield (G:=H) (H:=G) e := hpol
    exact RootOver.PolyK.comp both.1 pe
  · have pe : RootOver.PolyK (separableClosure F B).toSubfield (G:=G) (H:=H) e.symm := hpi
    exact RootOver.PolyK.comp pe both.2
  intro g x
  obtain ⟨y,hy,ey⟩ := heq g x
  have ye : e y = twist L d g (e x) := m_inj (by rw [mt];exact ey)
  refine ⟨y,hy,fun i j => ?_⟩
  change mat ((b*c⁻¹)*e y*(b*c⁻¹)⁻¹) (σ g i) (σ g j) =
    g (mat ((b*c⁻¹)*e x*(b*c⁻¹)⁻¹) i j)
  rw [ye,gu,act_m,RPar.Roots.ga_idx]
