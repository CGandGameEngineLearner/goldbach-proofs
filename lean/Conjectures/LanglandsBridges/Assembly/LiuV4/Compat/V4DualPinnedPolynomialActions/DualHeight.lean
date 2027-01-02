-- Adapted from the community proof Conjectures.LanglandsBridges.V4DualPinnedPolynomialActions.DualHeight in this repository.
-- Source revision 8fa8704ccaa999656a23ab15358d4ac9da0cd956, original Git blob 89757bf46957c9a1bf9597c01167788ff90fc917.
-- Import paths point to the compatible assembly copies. C3 is named PinOnlyC3 to avoid a declaration collision.
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4DualPinnedPolynomialActions.ModelLines

namespace PinHeight
noncomputable section
open Orbit4 PinnedJet PinBundle PinLines
open ResearchSupport.Defs.Ramanujan.PinOnlyC3 FL

variable {K : Type} [Field K] {n r : ℕ} {G : Subgroup (Sq K n)ˣ}
    {w : Fin n → Xr r} {R D : Finset (Xr r × Xr r)}
    {a b c d : Xr r} {T : TorusChart r G}

def reflectT (a b : Xr r) (t : SplitPoints r K) :=
  t * coEval b (wtEval a t)⁻¹

theorem twist (a b : Xr r) (t : SplitPoints r K) :
    reflectT a b t = PinMatrix.twist t a b := by
  funext i
  change t i * (wtEval a t)⁻¹ ^ b i = t i / wtEval a t ^ b i
  rw [inv_zpow,div_eq_mul_inv]

theorem coroot_bridge (ht : ∀ t, (T.t t).val = tor w t) :
    CorootOf T a b ↔ pairing a b = 2 ∧ ∃ g ∈ G, ∀ t,
      g.val * tor w t * g.inv = tor w (PinMatrix.twist t a b) := by
  refine and_congr_right (fun _ => ?_)
  constructor
  · rintro ⟨g,hg,he⟩
    refine ⟨g,hg,fun t => ?_⟩
    have h1 : g.val * (T.t t).val * g.inv = (T.t (reflectT a b t)).val :=
      congrArg Units.val (he t)
    rw [ht,ht,twist] at h1
    exact h1
  · rintro ⟨g,hg,he⟩
    refine ⟨g,hg,fun t => Units.ext ?_⟩
    change g.val * (T.t t).val * g.inv = (T.t (reflectT a b t)).val
    rw [ht,ht,twist]
    exact he t

theorem adjoint (a b x y : Xr r) :
    pairing (reflWeight a b x) y = pairing x (reflWeight b a y) := by
  unfold reflWeight
  rw [pair_sub_mul,pairing_comm x (y - pairing y a • b),pair_sub_mul,pairing_comm y x,
      pairing_comm y a,pairing_comm b x,mul_comm (pairing a y)]

theorem isometry (hab : pairing a b = 2) (x y : Xr r) :
    pairing (reflWeight a b x) (reflWeight b a y) = pairing x y := by
  rw [adjoint,reflWeight_sq (show pairing b a = 2 from (pairing_comm _ _).trans hab)]

theorem conjugate (hab : pairing a b = 2) (c d x : Xr r) :
    reflWeight a b (reflWeight c d (reflWeight a b x)) =
      reflWeight (reflWeight a b c) (reflWeight b a d) x := by
  let e := reflection a b hab
  change e (e x - pairing (e x) d • c) = x - pairing x (reflWeight b a d) • e c
  rw [map_sub,map_zsmul,show e (e x) = x from reflWeight_sq hab x,
    show pairing (e x) d = pairing x (reflWeight b a d) from adjoint a b x d]

theorem conjugateT (hab : pairing a b = 2) (c d : Xr r) (t : SplitPoints r K) :
    reflectT a b (reflectT c d (reflectT a b t)) =
      reflectT (reflWeight a b c) (reflWeight b a d) t := by
  have h (x : Xr r) :
      wtEval x (reflectT a b (reflectT c d (reflectT a b t))) =
        wtEval x (reflectT (reflWeight a b c) (reflWeight b a d) t) := by
    unfold reflectT
    rw [← wt_reflect,← wt_reflect,← wt_reflect,← wt_reflect,conjugate hab]
  have aux (s : SplitPoints r K) (i : Fin r) : wtEval (Pi.single i 1) s = s i := by
    change PI.CQ.character (Pi.single i 1) s = _
    rw [PI.CQ.character_single,zpow_one]
  funext i
  have e := h (Pi.single i 1)
  rwa [aux,aux] at e

theorem closed_coroot (hab : CorootOf T a b) (hcd : CorootOf T c d) :
    CorootOf T (reflWeight a b c) (reflWeight b a d) := by
  obtain ⟨hp,g,hg,ha⟩ := hab
  obtain ⟨hq,f,hf,hc⟩ := hcd
  refine ⟨(isometry hp c d).trans hq,g*f*g,G.mul_mem (G.mul_mem hg hf) hg,?_⟩
  intro t
  have gg (t) : g * T.t t * g⁻¹ = T.t (reflectT a b t) := ha t
  have ff (t) : f * T.t t * f⁻¹ = T.t (reflectT c d t) := hc t
  change _ = T.t (reflectT (reflWeight a b c) (reflWeight b a d) t)
  rw [← conjugateT hp,← gg,← ff,← gg]
  simp only [mul_inv_rev,mul_assoc]

variable [IsAlgClosed K]

theorem mem_data (h : Model G w R) (ht : ∀ t, (T.t t).val = tor w t) :
    (a,b) ∈ R ↔ Positive T G a ∧ CorootOf T a b := by
  rw [coroot_bridge ht]
  have he := h.2.2.2.2.2.2 a b
  refine he.trans (and_congr_left fun _ => ?_)
  constructor
  · rintro ⟨ha,Y,hy⟩
    obtain ⟨hn,hY,hwy⟩ := (pin_iff ht).mp hy
    exact positive (geom h) ha (show occurs T G a from ⟨Y,hY,hn,hwy⟩)
  · intro hp
    obtain ⟨Y,hY,hn,hwy⟩ := positive_occurs hp
    exact ⟨hp.choose_spec.1,Y,(pin_iff ht).mpr ⟨hn,hY,hwy⟩⟩

theorem mem_root (h : Model G w R) (ht : ∀ t, (T.t t).val = tor w t) :
    Positive T G a ↔ ∃ b, (a,b) ∈ R := by
  constructor
  · intro ha
    obtain ⟨b,hb⟩ := (reflection_exists (geom h) T).coroot a ha
    exact ⟨b,(mem_data h ht).mpr ⟨ha,hb⟩⟩
  · rintro ⟨b,hb⟩
    exact ((mem_data h ht).mp hb).1

theorem closed_pairs (h : Model G w R) (hab : (a,b) ∈ R) (hcd : (c,d) ∈ R) :
    (reflWeight a b c,reflWeight b a d) ∈ R := by
  obtain ⟨T,ht⟩ := torus h
  obtain ⟨_,hba⟩ := (mem_data h ht).mp hab
  obtain ⟨hc,hd⟩ := (mem_data h ht).mp hcd
  exact (mem_data h ht).mpr ⟨reflect_positive T le_rfl hba hc,closed_coroot hba hd⟩

omit [IsAlgClosed K] in
theorem pair_of_mem (h : Model G w R) (hab : (a,b) ∈ R) : pairing a b = 2 :=
  ((h.2.2.2.2.2.2 a b).mp hab).2.1

def height (v : Xr r) : Weight r →+ ℤ where
  toFun x := pairing x v
  map_zero' := by simp [pairing]
  map_add' x y := pair_add x y v

/-- Integral Gram transform built from the actual coroots of this model. -/
def gram (R : Finset (Xr r × Xr r)) (v : Xr r) : Weight r →+ ℤ where
  toFun x := ∑ p ∈ R, pairing x p.2 * pairing v p.2
  map_zero' := by simp [pairing]
  map_add' x y := by simp only [pair_add,add_mul,Finset.sum_add_distrib]

omit [IsAlgClosed K] in
theorem gram_pos (h : Model G w R) (hab : (a,b) ∈ R) : 0 < gram R a a := by
  change 0 < ∑ p ∈ R, pairing a p.2 * pairing a p.2
  apply Finset.sum_pos' (fun _ _ => mul_self_nonneg _)
  exact ⟨(a,b),hab,by change 0 < pairing a b * pairing a b; rw [pair_of_mem h hab];decide⟩

theorem gram_eq (h : Model G w R) (hab : (a,b) ∈ R) (v : Xr r) :
    2 * gram R v a = pairing b v * gram R a a := by
  have hp := pair_of_mem h hab
  have hq : pairing b a = 2 := (pairing_comm b a).trans hp
  let s : Xr r × Xr r → Xr r × Xr r := fun p => (reflWeight a b p.1,reflWeight b a p.2)
  have hs (p) (hm : p ∈ R) : s p ∈ R := closed_pairs h hab hm
  have hinv (p) (_ : p ∈ R) : s (s p) = p := by
    simp only [s,reflWeight_sq hp,reflWeight_sq hq]
  have he : gram R v a = pairing b v * gram R a a - gram R v a := by
    change (∑ p ∈ R, pairing a p.2 * pairing v p.2) =
      pairing b v * (∑ p ∈ R, pairing a p.2 * pairing a p.2) -
        (∑ p ∈ R, pairing a p.2 * pairing v p.2)
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_nbij' s s hs hs hinv hinv ?_
    intro p _
    have hz : pairing a (s p).2 = -pairing a p.2 := by
      change pairing a (reflWeight b a p.2) = _
      rw [← adjoint,reflWeight,pair_sub_mul,hp]
      ring
    have hv : pairing v (s p).2 = pairing v p.2 - pairing b v * pairing a p.2 := by
      change pairing v (reflWeight b a p.2) = _
      rw [← adjoint,reflWeight,pair_sub_mul,pairing_comm v b]
    rw [hz,hv]
    ring
  omega

theorem gram_sign (h : Model G w R) (hab : (a,b) ∈ R) (v : Xr r) :
    (0 < gram R v a ↔ 0 < pairing b v) ∧ (gram R v a ≠ 0 ↔ pairing b v ≠ 0) := by
  have hp := gram_pos h hab
  have he := gram_eq h hab v
  constructor
  · have h1 : 0 < 2 * gram R v a ↔ 0 < pairing b v := by
      rw [he,mul_pos_iff_of_pos_right hp]
    omega
  · have h2 : 2 * gram R v a = 0 ↔ pairing b v = 0 := by
      rw [he,mul_eq_zero,or_iff_left hp.ne']
    omega

def chamber (T : TorusChart r G) (H : Weight r →+ ℤ) : Set (Weight r) :=
  {x | Positive T G x ∧ 0 < H x}

def chosen (D : Finset (Xr r × Xr r)) (v : Xr r) : Finset (Xr r × Xr r) := by
  classical
  let pos := D.filter fun u => 0 < PinCheck.dot u.1 v
  exact pos.filter fun u => ∀ x ∈ pos, ∀ y ∈ pos, u.1 ≠ x.1 + y.1

theorem unique (h : Model G w R) (hab : (a,b) ∈ R) (hac : (a,c) ∈ R) : b = c := by
  obtain ⟨_,h1,g,_,hg⟩ := (h.2.2.2.2.2.2 a b).mp hab
  obtain ⟨_,h2,f,_,hf⟩ := (h.2.2.2.2.2.2 a c).mp hac
  exact PinMatrix.coroot_unique h.2.2.2.1 h1 h2 g f hg hf

theorem primary (h : Model G w D) (ht : ∀ t, (T.t t).val = tor w t)
    (v : Xr r) (hv : ∀ p ∈ D, PinCheck.dot p.1 v ≠ 0) :
    (∀ x, Positive T G x → height v x ≠ 0) ∧
      (∀ x, extreme (chamber T (height v)) x → x ∈ (chosen D v).image Prod.fst) := by
  classical
  constructor
  · intro x hx
    obtain ⟨y,hy⟩ := (mem_root h ht).mp hx
    exact hv (x,y) hy
  intro x hx
  obtain ⟨y,hy⟩ := (mem_root h ht).mp hx.1.1
  refine Finset.mem_image.mpr ⟨(x,y),?_,rfl⟩
  unfold chosen
  simp only [Finset.mem_filter]
  refine ⟨⟨hy,hx.1.2⟩,?_⟩
  rintro ⟨a,b⟩ ⟨hab,hb⟩ ⟨c,d⟩ ⟨hcd,hd⟩ he
  change x = a+c at he
  have ha : a ∈ chamber T (height v) := ⟨(mem_root h ht).mpr ⟨b,hab⟩,hb⟩
  have hc : c ∈ chamber T (height v) := ⟨(mem_root h ht).mpr ⟨d,hcd⟩,hd⟩
  have eq : a = x := hx.2 a c ha hc 1 (by decide) (by rw [one_smul];exact he.symm)
  have eh := congrArg (height v) he
  rw [map_add,eq] at eh
  exact (ne_of_gt hc.2) (by omega)

theorem stays_positive (h : Model G w R) (ht : ∀ t, (T.t t).val = tor w t)
    {H : Weight r →+ ℤ} (hreg : ∀ x, Positive T G x → H x ≠ 0)
    (ha : extreme (chamber T H) a) (hab : (a,b) ∈ R)
    (hc : c ∈ chamber T H) (hne : c ≠ a) :
    0 < H (reflWeight a b c) := by
  have hr := ((mem_data h ht).mp hab).2
  have hx : Positive T G (reflWeight a b c) := reflect_positive T le_rfl hr hc.1
  by_contra hn
  have hlt := lt_of_le_of_ne (le_of_not_gt hn) (hreg _ hx)
  have hneg : -(reflWeight a b c) ∈ chamber T H := by
    refine ⟨pos_neg T (L := G) (fun x hp => (reflection_exists (geom h) T).coroot x hp) hx,?_⟩
    rwa [map_neg,neg_pos]
  have he : c + -(reflWeight a b c) = pairing c b • a := by unfold reflWeight; abel
  have hs := congrArg H he
  rw [map_add,map_zsmul,zsmul_eq_mul] at hs
  have hpos := add_pos hc.2 hneg.2
  rw [hs] at hpos
  exact hne (ha.2 c _ hc hneg _ (pos_of_mul_pos_left hpos ha.1.2.le) he)

theorem swap_iff {x y : Xr r} : (x,y) ∈ D.image Prod.swap ↔ (y,x) ∈ D := by
  classical
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,hp,e⟩ := Finset.mem_image.mp h
    change (b,a) = (x,y) at e
    cases e
    exact hp
  · exact fun h => Finset.mem_image.mpr ⟨(y,x),h,rfl⟩

/-- The positive chamber for the dual model need not be chosen independently.
The Gram height transports its sign from the supplied vector on the other lattice. -/
theorem dual (h : Model G w (D.image Prod.swap)) (ht : ∀ t, (T.t t).val = tor w t)
    (v : Xr r) (hv : ∀ p ∈ D, PinCheck.dot p.1 v ≠ 0) :
    (∀ x, Positive T G x → gram (D.image Prod.swap) v x ≠ 0) ∧
      (∀ x, extreme (chamber T (gram (D.image Prod.swap) v)) x →
        x ∈ (chosen D v).image Prod.snd) := by
  classical
  let H := gram (D.image Prod.swap) v
  have hreg (x) (hx : Positive T G x) : H x ≠ 0 := by
    obtain ⟨y,hy⟩ := (mem_root h ht).mp hx
    exact (gram_sign h hy v).2.mpr (hv (y,x) (swap_iff.mp hy))
  refine ⟨hreg,?_⟩
  intro x hx
  obtain ⟨y,hy⟩ := (mem_root h ht).mp hx.1.1
  have hypos : 0 < pairing y v := (gram_sign h hy v).1.mp hx.1.2
  refine Finset.mem_image.mpr ⟨(y,x),?_,rfl⟩
  unfold chosen
  simp only [Finset.mem_filter]
  refine ⟨⟨swap_iff.mp hy,hypos⟩,?_⟩
  rintro ⟨b,a⟩ ⟨hab,hb⟩ ⟨d,c⟩ ⟨hcd,hd⟩ he
  change y = b+d at he
  change 0 < pairing b v at hb
  change 0 < pairing d v at hd
  have eh := congrArg (height v) he
  rw [map_add] at eh
  change pairing y v = pairing b v + pairing d v at eh
  have transform (z u : Xr r) (hu : (u,z) ∈ D) (hpos : 0 < pairing u v)
      (hu' : pairing u v < pairing y v) : 0 < pairing (reflWeight y x u) v := by
    have hzu : (z,u) ∈ D.image Prod.swap := swap_iff.mpr hu
    have hz : z ∈ chamber T H :=
      ⟨(mem_root h ht).mpr ⟨u,hzu⟩,(gram_sign h hzu v).1.mpr hpos⟩
    have hne : z ≠ x := by
      rintro rfl
      have eu := unique h hzu hy
      exact hu'.ne (congrArg (fun l => pairing l v) eu)
    exact (gram_sign h (closed_pairs h hy hzu) v).1.mp
      (stays_positive h ht hreg hx hy hz hne)
  have hi := add_pos (transform a b hab hb (by omega)) (transform c d hcd hd (by omega))
  have hyx : pairing y x = 2 := (pairing_comm y x).trans (pair_of_mem h hy)
  let e := reflection y x hyx
  change 0 < pairing (e b) v + pairing (e d) v at hi
  rw [← pair_add,← map_add,← he,show e y = -y from reflection_self hyx] at hi
  have hn : pairing (-y) v = -pairing y v := map_neg (height v) y
  rw [hn] at hi
  omega

end
end PinHeight
