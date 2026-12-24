import Mathlib
import Conjectures.Bsd.ClosureC04RTheory.Compat

/- Adapted from openai/math, Copyright OpenAI contributors, Apache-2.0,
   revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   OAI/NumberTheory/BSD/RADCOM/C04/Slot/Ops/{Tensor,Map}.lean,
   C03/Slope/BundleLaw.lean and C03/Coh/Tensor.lean.
   Changes for the exported axioms: recover neutrality via two scalar
   tilts, compute the saturated kernel directly, and construct finite
   biproduct comparisons from the projection and inclusion relations. -/
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.SeedC04
open Sheet.Map.Total
open MeasureTheory Filter Topology
noncomputable section
namespace RNeutral

section
open Conjectures.Bsd.C04RTheoryCompat
variable {W : Coh} {A B : W.C.Ob} {X Y : W.G.Cut} {U : W.C.Cut}

theorem below_sat (r : W.Reg B Y) (u : U ≤ B.full) (e : W.η.cut U ≤ Y) :
    U ≤ W.sat B Y := by
  obtain ⟨b,eb⟩ := sat_spec r
  let q := B.proj (W.sat B Y)
  have k : q.ker = W.sat B Y := Ob.ker_proj b.le
  have z : U ≤ q.src.full := by rw [Ob.src_proj]; exact u
  have t : W.Bundle q.tgt := by rw [Ob.tgt_proj]; exact b.bundle
  rw [← k, ← Arr.map_eq_bot_iff z]
  apply (W.bundle_iff _).mp t (q.map_le_full _)
  rw [Conjectures.Bsd.C04RTheoryCompat.cut_map W.η q U (all _) (all _) z]
  apply bot_unique
  apply ((W.η.arr q).map_mono (e.trans (show Y ≤ W.η.cut q.ker by rw [k,eb]))).trans
  rw [← Conjectures.Bsd.C04RTheoryCompat.cut_map W.η q q.ker (all _) (all _) q.ker_le_full,Arr.map_ker,Conjectures.Bsd.C04RTheoryCompat.cut_bot W.η]

theorem empty_deg (a : W.Bundle A) : W.deg A ⊥ = 0 := by
  have r : W.Reg A ⊥ := ⟨⟨a,bot_le⟩,⊥,bot_le,Conjectures.Bsd.C04RTheoryCompat.cut_bot W.η⟩
  obtain ⟨b,e⟩ := sat_spec r
  unfold Coh.deg
  rw [(W.bundle_iff _).mp a b.le e]
  exact W.charge.zero

theorem ob_mul [W.Here] (A B : W.C.Ob) : W.η.ob (A*B) = W.η.ob A * W.η.ob B := by
  have h := (W.η.splits.split_on A B).src
  change (W.η.split A B).src = _ at h
  rw [Map.StrictMul.split_id A B (all _) (all _), Ob.src_id] at h
  exact h.symm

theorem rank_mul [W.Here] (A B : W.C.Ob) : W.r (A*B) = W.r A * W.r B := by
  unfold Coh.r
  rw [ob_mul, ← Ob.len_full, Rectangle.full_mul, ProductLength.len_mul le_rfl le_rfl,
    Ob.len_full, Ob.len_full]

theorem anchor_mul {C : Sheet} [C.Length] [C.Complete] [C.Tensor] [C.Rectangle]
    (M N : C.Ob) (s : ℝ) : M.tensorFlag N (anchor s) (anchor s) = anchor (s+s) := by
  have l : M.lFlag N (anchor s) = anchor s := by
    refine Eq.trans ?_ (Cut.ofCuts_atCut (anchor s : (M*N).Flag))
    unfold Ob.lFlag Ob.ofCuts
    apply congrArg (M*N).full.ofCuts
    funext t
    by_cases h : t ≤ s <;> simp only [atCut,cut_anchor,h,↓reduceIte]
    · exact (Rectangle.full_mul M N).symm
    · exact Rectangle.bot_mul N.full
  have r : M.rFlag N (anchor s) = anchor s := by
    refine Eq.trans ?_ (Cut.ofCuts_atCut (anchor s : (M*N).Flag))
    unfold Ob.rFlag Ob.ofCuts
    apply congrArg (M*N).full.ofCuts
    funext t
    by_cases h : t ≤ s <;> simp only [atCut,cut_anchor,h,↓reduceIte]
    · exact (Rectangle.full_mul M N).symm
    · exact Rectangle.mul_bot M.full
  rw [Ob.tensorFlag,l,r,cadd_anchor,shift_anchor]

theorem zero_iff (a : SLaw) (s : ℝ) : a.call s = 0 ↔ ∀ᵐ x ∂a.μ, x ≤ s := by
  have hi : Integrable (fun x => max (x - s) 0) a.μ :=
    (a.integrable.sub (integrable_const s)).sup (integrable_const 0)
  rw [SLaw.call,integral_eq_zero_iff_of_nonneg (f := fun x => max (x-s) 0) (fun x => le_max_right _ _) hi]
  constructor
  · intro h
    filter_upwards [h] with x hx
    exact sub_nonpos.mp ((le_max_left _ _).trans (show max (x-s) 0 = 0 from hx).le)
  · intro h
    filter_upwards [h] with x hx
    exact max_eq_right (sub_nonpos.mpr hx)

theorem prod_zero (a b : SLaw) (s : ℝ) :
    (a*b).call s = 0 ↔ ∀ᵐ x ∂a.μ, ∀ᵐ y ∂b.μ, x + y ≤ s := by
  rw [zero_iff, SLaw.μ_mul, Measure.conv, ae_map_iff (by fun_prop) measurableSet_Iic,
    Measure.ae_prod_iff_ae_ae (measurableSet_le (by fun_prop) measurable_const)]

variable [W.Here]
def tilted (W : Coh) [W.Here] (A : W.C.Ob) (s : ℝ) :=
  (W.D A).tilt (fun _ : Fin 1 => (anchor s : (W.η.ob A).Flag))

theorem shift_score (r : W.Reg A X) (s t : ℝ) :
    (tilted W A s).score t X = W.deg A X + (s-t)*len X := by
  rw [tilted, Deg.score, Deg.deg_tilt, Fin.sum_univ_one, pair_anchor_left,Coh.D_deg]
  have e : len (indic ((W.η.ob A).full.bound X)) = len X := by
    rw [indic, len_ind]
    change len (X ⊓ (W.η.ob A).full) = len X
    rw [inf_eq_left.mpr r.le]
  rw [e]
  ring

theorem shift_mul (a : W.Bundle A) (b : W.Bundle B) (s : ℝ) :
    (tilted W (A*B) (s+s)).slope = (tilted W A s).slope * (tilted W B s).slope := by
  unfold tilted
  rw [← Coh.TiltCompat.mul a b]
  simp only [anchor_mul]
  exact congrArg (fun T : W.G.Ob => ((W.D (A*B)).tilt
    (fun _ : Fin 1 => (anchor (s+s) : T.Flag))).slope) (ob_mul A B)

theorem shift_call (a : W.Neutral A) (s t : ℝ) :
    (tilted W A s).slope.call t = W.r A * max (s-t) 0 := by
  have f : W.Reg A (W.η.ob A).full :=
    ⟨⟨a.bundle,le_rfl⟩,A.full,le_rfl,Conjectures.Bsd.C04RTheoryCompat.cut_full W.η (all A)⟩
  have z : W.Reg A ⊥ := ⟨⟨a.bundle,bot_le⟩,⊥,bot_le,Conjectures.Bsd.C04RTheoryCompat.cut_bot W.η⟩
  have fd : W.deg A (W.η.ob A).full = 0 := by
    have e := (sat_spec f).1.le.antisymm (below_sat f le_rfl (Conjectures.Bsd.C04RTheoryCompat.cut_full W.η (all A)).le)
    rw [Coh.deg,e]
    exact a.eq
  have val (u : ℝ) : (tilted W A s).H u = W.r A * max (s-u) 0 := by
    let V := (tilted W A s).score u '' {X | W.Reg A X}
    have ub : W.r A * max (s-u) 0 ∈ upperBounds V := by
      rintro _ ⟨X,hX,rfl⟩
      rw [shift_score hX]
      refine (add_le_of_nonpos_left (a.le hX)).trans ?_
      rw [mul_comm (W.r A)]
      exact mul_le_mul (le_max_left ..) (len_mono (show W.Reg A X from hX).le) X.len_nonneg (le_max_right ..)
    change sSup V = _
    refine le_antisymm (csSup_le ⟨_,⊥,z,rfl⟩ ub) ?_
    apply le_csSup ⟨_,ub⟩
    by_cases hu : s-u ≤ 0
    · refine ⟨⊥,z,?_⟩
      rw [shift_score z,Cut.len_bot,empty_deg a.bundle,max_eq_right hu,mul_zero,mul_zero,add_zero]
    · refine ⟨_,f,?_⟩
      rw [shift_score f,fd,zero_add,Ob.len_full,max_eq_left (le_of_not_ge hu),mul_comm]
      rfl
  have ex : ∃ σ : SLaw, σ.call = (tilted W A s).H := by
    refine ⟨(SLaw.dirac s).scale (W.r A),funext fun u => ?_⟩
    rw [val,SLaw.call,SLaw.scale,SLaw.μ_smul,SLaw.μ_dirac,integral_smul_nnreal_measure,
      integral_dirac,NNReal.smul_def,Real.coe_toNNReal _ (show 0 ≤ W.r A from (W.η.ob A).rk_nonneg)]
    rfl
  exact (congrFun (Classical.epsilon_spec ex) t).trans (val t)

theorem neutral_mul (a : W.Neutral A) (b : W.Neutral B) : W.Neutral (A*B) := by
  have ab := a.bundle.mul b.bundle
  refine Coh.neutral_iff.mpr ⟨ab,by rw [W.d_mul a.bundle, a.eq,b.eq,mul_zero,zero_mul,add_zero],?_⟩
  intro X r
  by_contra! h
  have pos : 0 < len X := by
    refine lt_of_le_of_ne X.len_nonneg ?_
    intro hz
    rw [cut_eq_bot_of_len hz.symm,empty_deg ab] at h
    exact lt_irrefl _ h
  have pr : 0 < W.r A * W.r B := by
    rw [← rank_mul]
    exact lt_of_lt_of_le pos (len_mono r.le)
  have high (s : ℝ) : 0 < (tilted W (A*B) s).H s := by
    obtain ⟨c,hc⟩ := Coh.Metric.bdd ab
    have bd : BddAbove ((tilted W (A*B) s).score s '' {Y | W.Reg (A*B) Y}) := by
      refine ⟨c,?_⟩
      rintro _ ⟨Y,hY,rfl⟩
      rw [shift_score hY,sub_self,zero_mul,add_zero]
      exact hc hY
    have le := le_csSup bd (show (tilted W (A*B) s).score s X ∈ _ from ⟨X,r,rfl⟩)
    rw [shift_score r,sub_self,zero_mul,add_zero] at le
    exact h.trans_le le
  have vanish (s : ℝ) : (tilted W (A*B) (s+s)).slope.call (s+s) = 0 := by
    rw [shift_mul a.bundle b.bundle,prod_zero]
    have ha := (zero_iff (tilted W A s).slope s).mp (by rw [shift_call a,sub_self,max_self,mul_zero])
    have hb := (zero_iff (tilted W B s).slope s).mp (by rw [shift_call b,sub_self,max_self,mul_zero])
    exact ha.mono fun x hx => hb.mono fun y hy => add_le_add hx hy
  have noLaw (s : ℝ) : (fun σ : SLaw => σ.call = (tilted W (A*B) (s+s)).H) = fun _ => False := by
    funext σ
    apply propext
    refine iff_false_intro fun he => ?_
    have ex : ∃ τ : SLaw, τ.call = (tilted W (A*B) (s+s)).H := ⟨σ,he⟩
    have eq : (tilted W (A*B) (s+s)).slope.call = (tilted W (A*B) (s+s)).H :=
      Classical.epsilon_spec ex
    exact (high (s+s)).ne ((vanish s).symm.trans (congrFun eq _))
  have same : (tilted W (A*B) (1+1)).slope = (tilted W (A*B) (0+0)).slope :=
    congrArg Classical.epsilon ((noLaw 1).trans (noLaw 0).symm)
  have v := vanish 0
  rw [← same, zero_add,shift_mul a.bundle b.bundle,prod_zero] at v
  have az : (tilted W A 1).slope.call 0 = 0 := by
    apply (zero_iff ..).mpr
    filter_upwards [v] with x hx
    by_contra! hx'
    have bz : (tilted W B 1).slope.call 0 = 0 :=
      (zero_iff ..).mpr (hx.mono fun y hy => by linarith)
    simp [shift_call b] at bz
    rw [bz,mul_zero] at pr
    exact lt_irrefl _ pr
  simp [shift_call a] at az
  rw [az,zero_mul] at pr
  exact lt_irrefl _ pr
end

section
open Conjectures.Bsd.C04RTheoryCompat
section
variable {C : Sheet} [C.Ab] [C.Tensor] [C.Rectangle] {Z : C.Ob}
theorem im_right (f : C.Arr) (Z : C.Ob) : (f*Z.id).im = f.im * Z.full := by
  unfold Arr.im
  rw [Tensor.src_mul,Rectangle.full_mul,Rectangle.map_mul le_rfl le_rfl,Ob.src_id,Ob.map_id,inf_idem]

theorem ker_right (f : C.Arr) (b : Z.Flat) : (f*Z.id).ker = f.ker * Z.full := by
  have e : Exact (f.src.incl f.ker) f := ⟨Ob.tgt_incl ..,Ob.im_incl f.ker_le_full⟩
  rw [← (b e).eq,im_right,e.eq]

theorem iso_right {f : C.Arr} (h : f.Iso) (b : Z.Flat) : (f*Z.id).Iso := by
  constructor
  · rw [Arr.Mono,ker_right f b,show f.ker = ⊥ from h.1,Rectangle.bot_mul]
  · rw [Arr.Epi,im_right,show f.im = f.tgt.full from h.2,Tensor.tgt_mul,Ob.tgt_id,Rectangle.full_mul]

theorem rcomp {f g : C.Arr} (h : f.tgt = g.src) (Z : C.Ob) :
    (g.comp f) * Z.id = (g*Z.id).comp (f*Z.id) := by
  have e := Tensor.comp_mul_comp (h := Z.id) (k := Z.id) h (by rw [Ob.tgt_id,Ob.src_id])
  rwa [Arr.comp_id (Ob.src_id Z)] at e
end
variable {W : Coh} [W.Here] {A B Z : W.C.Ob} {f : W.C.Arr} {v : W.Place}
theorem eta_right (f : W.C.Arr) (Z : W.C.Ob) : W.η.arr (f*Z.id) = W.η.arr f * (W.η.ob Z).id := by
  have e := Map.Sym.natural (F:=W.η) f Z.id (all _) (all _) (all _) (all _)
  change (W.η.arr f * W.η.arr Z.id).comp (W.η.split f.src Z.id.src) = (W.η.split f.tgt Z.id.tgt).comp (W.η.arr (f*Z.id)) at e
  rw [Map.StrictMul.split_id _ _ (all _) (all _),Map.StrictMul.split_id _ _ (all _) (all _),
    Arr.comp_id (by rw [Tensor.src_mul,(Conjectures.Bsd.C04RTheoryCompat.arr_on W.η f).src,(Conjectures.Bsd.C04RTheoryCompat.arr_on W.η Z.id).src]),
    Arr.id_comp (by rw [(Conjectures.Bsd.C04RTheoryCompat.arr_on W.η _).tgt,Tensor.tgt_mul,ob_mul]),W.η.arr_id' Z (all _)] at e
  exact e.symm

theorem red_right (v : W.Place) (d : ℝ) (f : W.C.Arr) (Z : W.C.Ob) :
    v.redArr d (f*Z.id) = v.redArr d f * Z.id := (mul_assoc ..).symm

theorem power_right (v : W.Place) (d : ℝ) (A Z : W.C.Ob) :
    v.power d (A*Z) = v.power d A * Z.full := by
  unfold Coh.Place.power Coh.Place.incoming
  rw [Tensor.id_mul,← mul_assoc,im_right]

theorem sharp_right {l u : ℝ} (h : v.Sharp A B f l u) (b : W.Bundle Z) :
    v.Sharp (A*Z) (B*Z) (f*Z.id) l u := by
  refine ⟨⟨h.source.mul b,h.target.mul b,⟨?_,?_⟩,?_⟩,h.nonneg,h.le,?_,?_⟩
  · rw [Tensor.src_mul,h.on.src,Ob.src_id]
  · rw [Tensor.tgt_mul,h.on.tgt,Ob.tgt_id]
  · rw [eta_right]
    exact iso_right h.generic (Biexact.flat _)
  · rw [im_right,power_right]
    exact mul_le_mul_cut h.lower le_rfl
  · rw [im_right,power_right]
    exact mul_le_mul_cut h.upper le_rfl

theorem sat_kernel (a : W.Bundle A) (t : W.Bundle f.tgt) (e : f.src = A) :
    W.sat A (W.η.arr f).ker = f.ker ∧ W.Bundle (A.quot f.ker) := by
  have u : f.ker ≤ A.full := e ▸ f.ker_le_full
  have r : W.Reg A (W.η.arr f).ker := by
    refine ⟨⟨a,?_⟩,f.ker,u,cut_ker W.η f⟩
    rw [← e,← (Conjectures.Bsd.C04RTheoryCompat.arr_on W.η f).src]
    exact Arr.ker_le_full _
  obtain ⟨b,eb⟩ := sat_spec r
  have eq : W.sat A (W.η.arr f).ker = f.ker := by
    refine le_antisymm ?_ (below_sat r u (cut_ker W.η f).le)
    have w : W.sat A (W.η.arr f).ker ≤ f.src.full := by rw [e]; exact b.le
    apply (Arr.map_eq_bot_iff w).mp
    apply (W.bundle_iff _).mp t (f.map_le_full _)
    rw [Conjectures.Bsd.C04RTheoryCompat.cut_map W.η _ _ (all _) (all _) w,eb,Arr.map_ker]
  exact ⟨eq,eq ▸ b.bundle⟩

theorem deg_right (a : W.Bundle A) (b : W.Neutral Z) (t : W.Bundle f.tgt) (e : f.src = A) :
    W.deg (A*Z) (W.η.arr (f*Z.id)).ker = W.deg A (W.η.arr f).ker * W.r Z := by
  have u : f.ker ≤ A.full := by rw [← e]; exact f.ker_le_full
  have tb : W.Bundle (f*Z.id).tgt := by rw [Tensor.tgt_mul,Ob.tgt_id]; exact t.mul b.bundle
  have es : (f*Z.id).src = A*Z := by rw [Tensor.src_mul,Ob.src_id,e]
  obtain ⟨eq,hb⟩ := sat_kernel a t e
  rw [Coh.deg,Coh.deg,(sat_kernel (a.mul b.bundle) tb es).1,ker_right f b.bundle.flat,eq]
  have hh := charge_mul_full (W:=W) u Z
  rw [W.d_mul hb,W.d_mul a,b.eq,mul_zero,mul_zero,zero_add,zero_add] at hh
  have hq : W.d (A.quot f.ker) = W.d A - W.charge f.ker := W.charge.obj_quot A f.ker u
  rw [hq,sub_mul] at hh
  linarith
end

section
section
variable {C : Sheet} [C.Tensor] [C.Ab] [C.Rectangle] {X Y Z : C.Ob} {ι : Type}
theorem onR {f : C.Arr} (h : f.On X Y) (Z : C.Ob) : (f*Z.id).On (X*Z) (Y*Z) :=
  ⟨by rw [Tensor.src_mul,h.src,Ob.src_id],by rw [Tensor.tgt_mul,h.tgt,Ob.tgt_id]⟩

theorem zeroR (X Y Z : C.Ob) : X.zero Y * Z.id = (X*Z).zero (Y*Z) := by
  have h := onR (show (X.zero Y).On X Y from ⟨rfl,rfl⟩) Z
  have p : (X.zero Y).Par (X.zero Y) := ⟨rfl,rfl⟩
  have e : X.zero Y + X.zero Y = X.zero Y := by
    refine Arr.ext rfl rfl ?_
    intro x
    rw [Arr.add_apply p]
    exact zero_add _
  have he := Tensor.add_mul p Z.id
  rw [e] at he
  refine Arr.ext h.src h.tgt fun x => ?_
  have hx := congrArg (fun f : C.Arr => f.run x) he
  rw [Arr.add_apply (h.par h)] at hx
  exact (add_left_cancel ((add_zero _).trans hx)).symm

theorem sumR (X Y Z : C.Ob) (f : ι → C.Arr) (hf : ∀ i, (f i).On X Y)
    (s : Finset ι) : X.sum Y s f * Z.id = (X*Z).sum (Y*Z) s (fun i => f i * Z.id) := by
  classical
  have ins {D E : C.Ob} {g : ι → C.Arr} (hg : ∀ i, (g i).On D E)
      {i : ι} {u : Finset ι} (hi : i ∉ u) :
      D.sum E (insert i u) g = g i + D.sum E u g := by
    refine Arr.ext (hg i).src.symm (hg i).tgt.symm fun x => ?_
    rw [Ob.sum_apply (fun j _ => hg j),Finset.sum_insert hi,Arr.add_apply
      (show (g i).Par (D.sum E u g) from hg i),Ob.sum_apply (fun j _ => hg j)]
  induction s using Finset.induction_on with
  | empty =>
    have empty (D E : C.Ob) (g : ι → C.Arr) : D.sum E ∅ g = D.zero E := by
      refine Arr.ext rfl rfl ?_
      intro x
      simp [Ob.sum]
      rfl
    rw [empty,empty,zeroR]
  | @insert i s hi ih =>
    rw [ins hf hi,ins (fun j => onR (hf j) Z) hi,
      Tensor.add_mul (show (f i).Par (X.sum Y s f) from hf i),ih]

variable [Finite ι]
theorem sumAllR (X Y Z : C.Ob) (f : ι → C.Arr) (hf : ∀ i, (f i).On X Y) :
    X.sumAll Y f * Z.id = (X*Z).sumAll (Y*Z) (fun i => f i * Z.id) :=
  sumR X Y Z f hf _

def tens (s : C.Stack ι) (Z : C.Ob) : C.Stack ι where
  part i := s.part i * Z
  total := s.total * Z
  inc i := s.inc i * Z.id
  pr i := s.pr i * Z.id
  inc_on i := onR (s.inc_on i) Z
  pr_on i := onR (s.pr_on i) Z
  pr_inc i := by
    rw [← rcomp ((s.inc_on i).tgt.trans (s.pr_on i).src.symm),s.pr_inc,Tensor.id_mul]
  pr_inc_ne {i j} hij := by
    rw [← rcomp ((s.inc_on j).tgt.trans (s.pr_on i).src.symm),s.pr_inc_ne hij,zeroR]
  sum_inc_pr := by
    have e := sumAllR s.total s.total Z (fun i => (s.inc i).comp (s.pr i))
      (fun i => (s.inc_on i).comp (s.pr_on i))
    rw [s.sum_inc_pr,← Tensor.id_mul] at e
    rw [e]
    apply congrArg ((s.total * Z).sumAll (s.total * Z))
    funext i
    exact (rcomp ((s.pr_on i).tgt.trans (s.inc_on i).src.symm) Z).symm

theorem total_ext (s : C.Stack ι) {f g : C.Arr} (hf : f.On s.total Y) (hg : g.On s.total Y)
    (h : ∀ i, f.comp (s.inc i) = g.comp (s.inc i)) : f = g := by
  let _ := Fintype.ofFinite ι
  apply Arr.ext (hf.src.trans hg.src.symm) (hf.tgt.trans hg.tgt.symm)
  intro x
  have e := congrArg (fun a : C.Arr => a.run x) s.sum_inc_pr
  rw [Ob.sumAll_apply (fun i => (s.inc_on i).comp (s.pr_on i))] at e
  have ex (a : C.Arr) (ha : a.On s.total Y) : a.run x = a.run (s.total.id.run x) := by
    rw [← Arr.comp_apply, Arr.comp_id ha.src]
  rw [ex f hf,ex g hg,← e,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun a : C.Arr => a.run ((s.pr i).run x)) (h i)

def bridge (s t : C.Stack ι) := s.desc t.total t.inc

theorem bridge_inc (s t : C.Stack ι) (e : s.part = t.part) (i : ι) :
    (bridge s t).comp (s.inc i) = t.inc i := by
  classical
  let _ := Fintype.ofFinite ι
  have ht (j : ι) : (t.inc j).On (s.part j) t.total := by rw [e]; exact t.inc_on j
  refine Arr.ext ((s.inc_on i).src.trans (ht i).src.symm) (ht i).tgt.symm fun x => ?_
  unfold bridge Stack.desc
  rw [Arr.comp_apply,Ob.sumAll_apply (fun j => (ht j).comp (s.pr_on j)),Finset.sum_eq_single i]
  · rw [Arr.comp_apply,← Arr.comp_apply (s.pr i),s.pr_inc,← Arr.comp_apply,Arr.comp_id (ht i).src]
  · intro j _ hji
    rw [Arr.comp_apply,← Arr.comp_apply (s.pr j),s.pr_inc_ne hji]
    exact map_zero _
  · simp

theorem bridge_inv (s t : C.Stack ι) (e : s.part = t.part) :
    (bridge t s).comp (bridge s t) = s.total.id := by
  apply total_ext s (Y:=s.total) ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
  intro i
  rw [Arr.comp_assoc,bridge_inc s t e,bridge_inc t s e.symm,Arr.id_comp (s.inc_on i).tgt]

theorem bridge_iso (s t : C.Stack ι) (e : s.part = t.part) : (bridge s t).Iso := by
  have h : ((bridge t s).comp (bridge s t)).Iso := by rw [bridge_inv s t e]; exact Ob.iso_id _
  have k : ((bridge s t).comp (bridge t s)).Iso := by rw [bridge_inv t s e.symm]; exact Ob.iso_id _
  exact ⟨h.1.of_comp,k.2.of_comp⟩

theorem liftR (s t : C.Stack ι) (Z X : C.Ob) (e : (tens s Z).part = t.part)
    (f : ι → C.Arr) (hf : ∀ i, (f i).On X (s.part i)) :
    t.lift (X*Z) (fun i => f i * Z.id) =
    (bridge (tens s Z) t).comp (s.lift X f * Z.id) := by
  let _ := Fintype.ofFinite ι
  have ht (i : ι) : (t.inc i).On (s.part i * Z) t.total := by
    change (t.inc i).On ((tens s Z).part i) _
    rw [e]; exact t.inc_on i
  have hl (i : ι) := (s.inc_on i).comp (hf i)
  unfold Stack.lift
  rw [sumAllR _ _ _ _ hl]
  refine Arr.ext rfl rfl fun x => ?_
  rw [Arr.comp_apply,Ob.sumAll_apply (fun i => (ht i).comp (onR (hf i) Z)),
    Ob.sumAll_apply (fun i => onR (hl i) Z),map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [rcomp ((hf i).tgt.trans (s.inc_on i).src.symm),Arr.comp_apply, Arr.comp_apply,
    ← Arr.comp_apply (bridge _ _)]
  exact congrArg (fun a : C.Arr => a.run ((f i * Z.id).run x)) (bridge_inc _ _ e i).symm

theorem red_bridge (s t : C.Stack ι) (e : s.part = t.part) (D : C.Ob) :
    (D.id * bridge s t).Iso := by
  have h (s t : C.Stack ι) (e : s.part = t.part) :
      ((D.id * bridge t s).comp (D.id * bridge s t)).Iso := by
    rw [← Tensor.comp_mul_comp (show D.id.tgt = D.id.src from rfl)
      (show (bridge s t).tgt = (bridge t s).src from rfl), bridge_inv s t e,
      Arr.id_comp (Ob.tgt_id D),← Tensor.id_mul]
    exact Ob.iso_id _
  exact ⟨(h s t e).1.of_comp,(h t s e.symm).2.of_comp⟩

def binary (X Y : C.Ob) : C.Stack Bool where
  part i := if i then X else Y
  total := HasPlus.plus X Y
  inc i := if i then X.inl Y else X.inr Y
  pr i := if i then X.fst Y else X.snd Y
  inc_on i := by cases i <;> exact ⟨rfl,rfl⟩
  pr_on i := by cases i <;> exact ⟨rfl,rfl⟩
  pr_inc i := by cases i; exact Ob.snd_inr; exact Ob.fst_inl
  pr_inc_ne {i j} h := by
    cases i <;> cases j
    · exact (h rfl).elim
    · exact Ob.snd_inl
    · exact Ob.fst_inr
    · exact (h rfl).elim
  sum_inc_pr := by
    refine Arr.ext rfl rfl fun x => ?_
    rw [Ob.sumAll_apply (by intro i; cases i <;> exact ⟨rfl,rfl⟩), Fintype.sum_bool]
    exact C.pair_fst_snd X Y x

theorem copair_inc {f g : C.Arr} (h : f.tgt = g.tgt) (i : Bool) :
    (f.copair g).comp ((binary f.src g.src).inc i) = if i then f else g := by
  have p : (f.comp (f.src.fst g.src)).Par (g.comp (f.src.snd g.src)) := ⟨rfl,h⟩
  cases i
  · change (f.copair g).comp (f.src.inr g.src) = g
    rw [Arr.copair,Arr.add_comp p,Arr.comp_assoc,Arr.comp_assoc,Ob.fst_inr,Ob.snd_inr,
      Arr.comp_zero,Arr.comp_id rfl]
    refine Arr.ext rfl h fun x => ?_
    rw [Arr.add_apply (show (g.src.zero f.tgt).Par g from ⟨rfl,h⟩)]
    exact zero_add _
  · change (f.copair g).comp (f.src.inl g.src) = f
    rw [Arr.copair,Arr.add_comp p,Arr.comp_assoc,Arr.comp_assoc,Ob.fst_inl,Ob.snd_inl,
      Arr.comp_zero,Arr.comp_id rfl]
    refine Arr.ext rfl rfl fun x => ?_
    rw [Arr.add_apply (show f.Par (f.src.zero g.tgt) from ⟨rfl,h⟩)]
    exact add_zero _

theorem copairR {f g : C.Arr} (h : f.tgt = g.tgt) (a : (f.copair g).Iso) (b : Z.Flat) :
    ((f * Z.id).copair (g * Z.id)).Iso := by
  let s := binary (f * Z.id).src (g * Z.id).src
  let t := tens (binary f.src g.src) Z
  have e : s.part = t.part := by
    funext i
    cases i
    · exact (onR (show g.On g.src g.tgt from ⟨rfl,rfl⟩) Z).src
    · exact (onR (show f.On f.src f.tgt from ⟨rfl,rfl⟩) Z).src
  have ht : (f * Z.id).tgt = (g * Z.id).tgt := by rw [Tensor.tgt_mul,Tensor.tgt_mul,h]
  have eq : (f*Z.id).copair (g*Z.id) = (f.copair g * Z.id).comp (bridge s t) := by
    refine total_ext s (Y := (f*Z.id).tgt) ⟨rfl,rfl⟩ ⟨rfl,by rw [Arr.tgt_comp,Tensor.tgt_mul,Tensor.tgt_mul];rfl⟩ ?_
    intro i
    rw [copair_inc ht,Arr.comp_assoc,bridge_inc s t e]
    change _ = (f.copair g * Z.id).comp ((binary f.src g.src).inc i * Z.id)
    rw [← rcomp (show ((binary f.src g.src).inc i).tgt = (f.copair g).src from
      ((binary f.src g.src).inc_on i).tgt),copair_inc h]
    cases i <;> rfl
  rw [eq]
  exact (iso_right a b).comp (bridge_iso s t e) (by rw [Tensor.src_mul,Ob.src_id];rfl)
end
end

section
section
variable {W : Coh} [W.Here] {P : GoodSet} {F : W.C.RF} {Z : W.C.Ob}
  {X Y : W.C.Radial}

theorem radial (h : X.RadialLaws P) (Z : W.C.Ob) : (X.right Z).RadialLaws P where
  valid e := onR (h.valid e) Z
  rad_zero {p u v} a := by
    change X.rad p u v * Z.id = (X.obj u * Z).zero (X.obj v * Z)
    rw [h.rad_zero a,zeroR]
  rad_self {p} hp u := by
    change X.rad p u u * Z.id = (X.obj u * Z).id
    rw [h.rad_self hp,Tensor.id_mul]
  rad_comp p {u v w} hu hv := by
    have h1 := h.valid.rad p u v
    have h2 := h.valid.rad p v w
    exact (rcomp (h1.tgt.trans h2.src.symm) Z).symm.trans
      (congrArg (· * Z.id) (h.rad_comp p hu hv))
  rad_comm p q {u v v' w} e := by
    have mid := (h.valid.rad p u v).tgt.trans (h.valid.rad q v w).src.symm
    have mid' := (h.valid.rad q u v').tgt.trans (h.valid.rad p v' w).src.symm
    exact (rcomp mid Z).symm.trans ((congrArg (· * Z.id) (h.rad_comm p q e)).trans (rcomp mid' Z))

theorem homR (x : X.Valid) (y : Y.Valid) {m : ℝ → W.C.Arr} (h : X.IsHom Y m) (Z : W.C.Ob) :
    (X.right Z).IsHom (Y.right Z) (fun i => m i * Z.id) where
  on i := onR (h.on i) Z
  comm e := by
    have mid := (x e).tgt.trans (h.on _).src.symm
    have mid' := (h.on _).tgt.trans (y e).src.symm
    exact (rcomp mid Z).symm.trans ((congrArg (· * Z.id) (h.comm e)).trans (rcomp mid' Z))

theorem laws (h : F.RFLaws P) (Z : W.C.Ob) : (F.right Z).RFLaws P where
  tape_laws := radial h.tape_laws Z
  slot_laws B := radial (h.slot_laws B) Z
  eval_hom B := homR h.valid.tape (h.valid.slot B) (h.eval_hom B) Z
  res_hom B A := homR (h.valid.slot B) (h.valid.slot A) (h.res_hom B A) Z
  res_zero {B A} e w := by
    change F.res B A w * Z.id = (F.S B w * Z).zero (F.S A w * Z)
    rw [h.res_zero e,zeroR]
  res_self B w := by
    change F.res B B w * Z.id = (F.S B w * Z).id
    rw [h.res_self,Tensor.id_mul]
  res_comp {B A D} ha hd w := by
    have mid := (h.valid.res B A w).tgt.trans (h.valid.res A D w).src.symm
    exact (rcomp mid Z).symm.trans (congrArg (· * Z.id) (h.res_comp ha hd w))
  res_eval {B A} ha w := by
    have mid := (h.valid.eval B w).tgt.trans (h.valid.res B A w).src.symm
    exact (rcomp mid Z).symm.trans (congrArg (· * Z.id) (h.res_eval ha w))

theorem tapeR (h : X.IsTape P) (b : W.Neutral Z) : (X.right Z).IsTape P where
  toRadialLaws := radial h.toRadialLaws Z
  neutral w := neutral_mul (h.neutral w) b
  rank w := by
    change W.r (X.obj w * Z) = W.r (X.obj 1 * Z) * max w 0
    rw [rank_mul,rank_mul,h.rank w]
    change X.mult * max w 0 * W.r Z = X.mult * W.r Z * max w 0
    ring
  two {p q} hp hq hn {u v} hu hv := by
    have mid := (h.valid.rad p u (u+v)).tgt.trans (h.valid.rad q v (u+v)).tgt.symm
    exact copairR mid (h.two hp hq hn hu hv) b.bundle.flat

theorem localR {v : W.Place} {f : W.C.Arr} (h : v.LocalIso f) (b : W.Neutral Z) :
    v.LocalIso (f * Z.id) := by
  intro d hd
  rw [red_right]
  exact iso_right (h d hd) b.bundle.flat

theorem jointR {ι : Type} [Finite ι] {A : ι → Box} {w : ℝ} {v : W.Place}
    (x : F.Valid) (h : v.LocalIso (F.joint A w)) (b : W.Neutral Z) :
    v.LocalIso ((F.right Z).joint A w) := by
  let s := F.slots A w
  let t := (F.right Z).slots A w
  have e : (tens s Z).part = t.part := rfl
  have he : (F.right Z).joint A w = (bridge (tens s Z) t).comp (F.joint A w * Z.id) :=
    liftR s t Z (F.T w) e (fun i => F.eval (A i) w) (fun i => x.eval (A i) w)
  rw [he]
  intro d hd
  let g := bridge (tens s Z) t
  let f := F.joint A w * Z.id
  let D := v.tape d
  have mid : f.tgt = g.src := by
    unfold f
    rw [Tensor.tgt_mul,Ob.tgt_id]
    rfl
  have c : D.id * g.comp f = (D.id * g).comp (D.id * f) := by
    rw [← Tensor.comp_mul_comp (show D.id.tgt = D.id.src from rfl) mid,Arr.id_comp (Ob.tgt_id D)]
  change (D.id * g.comp f).Iso
  rw [c]
  exact (red_bridge _ _ e D).comp (localR h b d hd) (by
    change (D.id*f).tgt = (D.id*g).src
    rw [Tensor.tgt_mul,Tensor.src_mul,Ob.tgt_id,Ob.src_id,mid])

theorem rhoR (F : W.C.RF) (Z : W.C.Ob) : (F.right Z).ρ = F.ρ * W.r Z :=
  rank_mul (F.T 1) Z

theorem defectR (h : F.IsRF P) (b : W.Neutral Z) (B : Box) (w : ℝ) :
    (F.right Z).defect B w = F.defect B w * W.r Z := by
  have g := h.toRFLaws.valid.eval B w
  have t : W.Bundle (F.eval B w).tgt := by rw [g.tgt]; exact h.bundle_S B w
  change W.d (F.S B w * Z) + W.deg (F.T w * Z) (W.η.arr (F.eval B w * Z.id)).ker =
    (W.d (F.S B w) + W.deg (F.T w) (W.η.arr (F.eval B w)).ker) * W.r Z
  rw [W.d_mul (h.bundle_S B w), b.eq, mul_zero,zero_add,deg_right (h.tape.bundle w) b t g.src,add_mul]

theorem transport (h : F.IsRF P) (b : W.Neutral Z) : (F.right Z).IsRF P where
  toRFLaws := laws h.toRFLaws Z
  tape := tapeR h.tape b
  bundle_S B w := (h.bundle_S B w).mul b.bundle
  rank_S B w := by
    change W.r (F.S B w * Z) = (F.right Z).ρ * B.mass
    rw [rank_mul,rhoR,h.rank_S]
    ring
  period := by
    intro p hp u ι inst A part
    exact jointR h.toRFLaws.valid (h.period hp part) b
  other B {p q} hp hq hn {u v} hu := localR (h.other B hp hq hn hu) b
  sharp B {p} hp {u v} hu := sharp_right (h.sharp B hp hu) b.bundle
  bound := by
    obtain ⟨K,hK⟩ := h.bound
    refine ⟨K,fun B w => ?_⟩
    change W.d (F.S B w * Z) ≤ (F.right Z).ρ * B.vol * (w + K * B.allowance)
    rw [W.d_mul (h.bundle_S B w),b.eq,mul_zero,zero_add,rhoR]
    exact (mul_le_mul_of_nonneg_right (hK B w) (show 0 ≤ W.r Z from (W.η.ob Z).rk_nonneg)).trans_eq (by ring)
  crossing {p} hp {d} hd {B A} align := by
    filter_upwards [h.crossing hp hd align] with w hw
    change ((W.place p).redArr d (F.eval B w * Z.id)).ker ≤ ((W.place p).redArr d (F.eval A w * Z.id)).ker
    rw [red_right,red_right,ker_right _ b.bundle.flat,ker_right _ b.bundle.flat]
    exact Conjectures.Bsd.C04RTheoryCompat.mul_le_mul_cut hw le_rfl
  full B := by
    have tend := (h.full B).mul_const (W.r Z)
    rw [zero_mul] at tend
    exact tend.congr' (Eventually.of_forall fun w => (defectR h b B w).symm)
end
end

end RNeutral
end

theorem Conjectures.Bsd.C04RTheoryImpl_RightNeutral : (∀ {W : Conjectures.Bsd.SeedC03.Coh} [W.Here] {P : Conjectures.Bsd.SeedC04.GoodSet} {F : W.C.RF} {A : W.C.Ob}, F.IsRF P → W.Neutral A → (F.right A).IsRF P) := by
  intro W inst P F A h b
  exact RNeutral.transport h b
