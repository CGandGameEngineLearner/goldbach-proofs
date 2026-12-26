import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part01Base
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part23EqualSingleDupRidge
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part24VertRigid
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part26ParDupCases
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part30ParSeamsStaticEven
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part31BorderTable
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part32ParSeamsEdgeBase
import Conjectures.ReluMaxWidth.SecondLayerSaturation

/- ParSliceDry -/
section
noncomputable section
namespace MaxFive.Twin.Vert.Frame

variable {m : Twin} {v : m.Vert} (f : v.Frame) {a b c d l r : ℝ}

private lemma rev_shift (h : m.ParEdge l r) (hk : 0 < v.k) (p : f.Regular a b) :
    f.F.ap (-(v.low a b)) (-v.y) + f.F.u.d (-(v.low a b)) (-v.y) = 0 := by
  have e := f.reg_lt p
  have j : f.F.AtBit (-(v.low a b)) 1 :=
    ⟨p.2.1.neg,.inr ⟨rfl,v.g_rev_pos hk e⟩,v.edge_rev_zero h e⟩
  have z : peakJet (-(v.low a b)) (-v.y) = 0 := v.peak_rev_zero_neg e
  obtain ⟨t,n⟩ := f.edge_rev_off h hk p
  rcases m.v.sign with s|s
  · rw [f.F.bit_plus h.toParBase j,rel_of_nonpos (f.edge_t_off h hk s j.good),t] at z
    linarith only [z]
  · rw [f.F.bit_minus h.toParBase j,rel_of_nonpos (f.edge_n_off h hk s j.good),n] at z
    have u := f.F.par_ap_sub j.good (-v.y)
    rw [h.D] at u
    rw [h.delta_u] at z
    linarith only [z,u]

private lemma fixed_S (h : m.ParEdge l r) (hk : 0 < v.k) (p : f.Regular a b) :
    f.F.ap (v.low a b) v.y + f.F.u.d (v.low a b) v.y = m.shEdgeS.oddForm v.y := by
  let z := v.low a b
  let L (w x : X) := f.F.ap w x + f.F.u.d w x
  have j {w} (g : f.F.Good w) : Jet m.edgeS w (L w) :=
    (f.F.ap_jet g).add (f.F.u.jet g.u)
  have odd : Jet (fun x => m.edgeS x - m.edgeS (-x)) z
      (fun y => L z y - L (-z) (-y)) := (j p.2.1).sub ((j p.2.1.neg).comp_neg)
  rw [show (fun x => m.edgeS x - m.edgeS (-x)) = (fun x => m.shEdgeS.oddForm x) from
    funext fun x => (m.shEdgeS.oddForm_apply x).symm] at odd
  have e : L z v.y - L (-z) (-v.y) = m.shEdgeS.oddForm v.y :=
    congrFun (odd.unique (.lin _)) v.y
  rw [show L (-z) (-v.y) = 0 from f.rev_shift h hk p,sub_zero] at e
  exact e

private lemma loss_back {g : X → ℝ} (q : Profile m.W g) {z : X} (hz : g z = 0) (y : X) :
    q.loss z (-y) = rel (q.d z y - 2*q.K y) := by
  rw [q.loss_at hz]
  congr 1
  linarith only [q.d_sum z y]

private structure Law (f : v.Frame) (z : X) : Prop where
  base : f.F.n.d z v.y - f.F.t.d z v.y = m.shEdgeS.oddForm v.y - m.α v.y +
    m.f*m.v.s*f.F.v.d z v.y
  pos : m.v.s = 1 → Dry.pulse (f.F.t.K v.y) (f.F.t.d z v.y) =
    2*f.F.parK v.y + f.F.v.d z v.y
  neg : m.v.s = -1 → Dry.pulse (f.F.n.K v.y) (f.F.n.d z v.y) =
    f.F.v.d z v.y - m.v.delta v.y - 2*f.F.parK v.y

private lemma dry_law (h : m.ParEdge l r) (hk : 0 < v.k) (he : m.e = 1)
    (p : f.Regular a b) (hp : |b| < a ∨ |a| < |b|)
    (dry : m.N (v.low a b) = 0 ∧ m.T (v.low a b) = 0) :
    f.Law (v.low a b) := by
  have neq : |b| < |a| ∨ |a| < |b| := hp.imp_left (fun e => e.trans_le (le_abs_self a))
  have gn : m.u.g (v.low a b) < 0 := by
    rcases hp with q|q
    · exact v.g_lo_neg hk (f.reg_lt p) (q.trans_le (le_abs_self a)).ne'
        (.inr (.inr (.inl ((abs_nonneg b).trans q.le))))
    · exact v.low_Q hk (f.reg_lt p) q
  have g := f.edge_rise h p.2.1 gn
  unfold Field.parX at g
  constructor
  · have i := f.fixed_S h hk p
    rw [Field.ap,he,h.sign] at i
    linarith only [i]
  · intro s
    have a₀ : 0 < f.F.v.d (v.low a b) v.y := by
      rw [f.F.par_vd h.toParBase v.y_b,s,one_mul]
      linarith only [g]
    have i := f.F.bit_plus_sum h.toParBase (h.bit0 p.2.1 gn) v.y
    rw [f.low_peak p neq,s,rel_of_nonneg a₀.le,rel_of_nonpos (f.edge_t_off h hk s p.2.1),
      loss_back f.F.t dry.2,f.F.t.loss_at dry.2] at i
    unfold Dry.pulse
    linarith only [i]
  · intro s
    have a₀ : 0 < f.F.v.d (v.low a b) v.y - m.v.delta v.y := by
      rw [f.F.par_vminus h.toParBase v.y_b,s,neg_one_mul]
      linarith only [g]
    have i := f.F.bit_minus_sum h.toParBase (h.bit0 p.2.1 gn) v.y
    rw [f.low_peak p neq,s,rel_of_nonneg a₀.le,rel_of_nonpos (f.edge_n_off h hk s p.2.1),
      loss_back f.F.n dry.1,f.F.n.loss_at dry.1] at i
    unfold Dry.pulse
    linarith only [i]

private lemma ordered {z w : X} (p : f.Law z) (q : f.Law w) :
    f.F.n.d z v.y < f.F.n.d w v.y → f.F.t.d z v.y ≤ f.F.t.d w v.y := by
  intro hx
  refine Dry.align (g := f.F.v.d z v.y) (h := f.F.v.d w v.y)
    (t := f.F.t.K v.y) (n := f.F.n.K v.y) m.v.sign m.hf ?_ ?_ ?_ hx
  · linear_combination p.base - q.base
  · intro s
    linarith only [p.pos s,q.pos s]
  · intro s
    linarith only [p.neg s,q.neg s]

private lemma loss_forward {x x' y y' : ℝ} (e : x+x' = y+y')
    (h : rel (-x) + rel (-x') < rel (-y) + rel (-y')) :
    rel (x-0) + rel (x'-0) < rel (y-0) + rel (y'-0) := by
  simp only [sub_zero]
  linarith only [e,h,rel_sub_neg x,rel_sub_neg x',rel_sub_neg y,rel_sub_neg y']

private theorem dry_incompatible (h : m.ParEdge l r) (hk : v.k = 1) (he : m.e = 1)
    (p : f.Regular a b) (q : f.Regular c d) (p₀ : |b| < a) (q₀ : |c| < |d|)
    (inc : v.PQ f.F a b c d ∨ v.PQPlus f.F a b c d)
    (dry : ∀ {i j : ℝ}, f.Regular i j → |i| ≠ |j| →
      m.N (v.low i j) = 0 ∧ m.T (v.low i j) = 0) : False := by
  have kp : 0 < v.k := by rw [hk]; exact zero_lt_one
  have e := dry p (p₀.trans_le (le_abs_self a)).ne'
  have e' := dry (f.regular_neg p) (by rw [abs_neg,abs_neg]; exact (p₀.trans_le (le_abs_self a)).ne')
  have k := dry q q₀.ne
  have q₁ : |-c| < |-d| := by simpa only [abs_neg] using q₀
  have k' := dry (f.regular_neg q) q₁.ne
  have i := f.dry_law h kp he p (.inl p₀) e
  have j := f.dry_law h kp he q (.inr q₀) k
  have j' := f.dry_law h kp he (f.regular_neg q) (.inr q₁) k'
  rcases inc with inc|inc
  · have u := sub_neg.mp inc.2
    have w := sub_pos.mp inc.1
    change f.F.n.loss (v.low a b) (-v.y) + f.F.n.loss (v.low (-a) (-b)) (-v.y) <
      f.F.n.loss (v.low c d) (-v.y) + f.F.n.loss (v.low (-c) (-d)) (-v.y) at u
    change f.F.t.loss (v.low c d) (-v.y) + f.F.t.loss (v.low (-c) (-d)) (-v.y) <
      f.F.t.loss (v.low a b) (-v.y) + f.F.t.loss (v.low (-a) (-b)) (-v.y) at w
    rw [loss_back f.F.n e.1,loss_back f.F.n e'.1,loss_back f.F.n k.1,loss_back f.F.n k'.1] at u
    rw [loss_back f.F.t e.2,loss_back f.F.t e'.2,loss_back f.F.t k.2,loss_back f.F.t k'.2] at w
    exact Dry.incompatible ((f.n_sum p).trans (f.n_sum q).symm) ((f.t_sum p).trans (f.t_sum q).symm)
      u w (f.ordered i j) (f.ordered j i) (f.ordered i j') (f.ordered j' i)
  · have u := sub_neg.mp inc.2
    have w := sub_pos.mp inc.1
    change f.F.n.loss (v.low a b) v.y + f.F.n.loss (v.low (-a) (-b)) v.y <
      f.F.n.loss (v.low c d) v.y + f.F.n.loss (v.low (-c) (-d)) v.y at u
    change f.F.t.loss (v.low c d) v.y + f.F.t.loss (v.low (-c) (-d)) v.y <
      f.F.t.loss (v.low a b) v.y + f.F.t.loss (v.low (-a) (-b)) v.y at w
    rw [f.F.n.loss_at e.1,f.F.n.loss_at e'.1,f.F.n.loss_at k.1,f.F.n.loss_at k'.1] at u
    rw [f.F.t.loss_at e.2,f.F.t.loss_at e'.2,f.F.t.loss_at k.2,f.F.t.loss_at k'.2] at w
    have hn := (f.n_sum p).trans (f.n_sum q).symm
    have ht := (f.t_sum p).trans (f.t_sum q).symm
    exact Dry.incompatible hn ht (loss_forward hn u) (loss_forward ht.symm w)
      (f.ordered i j) (f.ordered j i) (f.ordered i j') (f.ordered j' i)

theorem dry_bad (h : m.ParEdge l r) (hk : v.k = 1) (he : m.e = 1)
    (p : f.Regular a b) (q : f.Regular c d) (p₀ : |b| < a) (q₀ : |c| < |d|)
    (inc : v.PQ f.F a b c d)
    (dry : ∀ {i j : ℝ}, f.Regular i j → |i| ≠ |j| →
      m.N (v.low i j) = 0 ∧ m.T (v.low i j) = 0) : False :=
  f.dry_incompatible h hk he p q p₀ q₀ (.inl inc) dry

theorem dry_bad_plus (h : m.ParEdge l r) (hk : v.k = 1) (he : m.e = 1)
    (p : f.Regular a b) (q : f.Regular c d) (p₀ : |b| < a) (q₀ : |c| < |d|)
    (inc : v.PQPlus f.F a b c d)
    (dry : ∀ {i j : ℝ}, f.Regular i j → |i| ≠ |j| →
      m.N (v.low i j) = 0 ∧ m.T (v.low i j) = 0) : False :=
  f.dry_incompatible h hk he p q p₀ q₀ (.inr inc) dry

end MaxFive.Twin.Vert.Frame
end
end

/- ParVertFinal -/
section
noncomputable section
namespace MaxFive.Twin.Vert.Frame

variable {m : Twin} {v : m.Vert} {l t r : ℝ}

theorem final_vert (f : v.Frame) (h : m.ParInterior l t r) (hk : v.k = 1)
    (inc : ∀ {a b c d : ℝ}, f.Regular a b → f.Regular c d → |b| < |a| → |c| < |d| →
      v.PQ f.F a b c d) : False := by
  have hp : 0 < v.k := by rw [hk]; exact zero_lt_one
  have g : EndData f l t r :=
    ⟨h.toParBase,h.lo,h.hi,h.zero,hk,inc,
      fun {_i _j} k e => f.high_total_base h.toParBase hp h.zero h.lo h.hi h.ne k e⟩
  rcases m.he with he | he
  · exact g.zero_impossible he
  · exact g.one_impossible h.toParRange he

theorem final_edge (f : v.Frame) (h : m.ParEdge l r) (hk : v.k = 1)
    (inc : ∀ {a b c d : ℝ}, f.Regular a b → f.Regular c d → |b| < |a| → |c| < |d| →
      v.PQ f.F a b c d) : False := by
  have hp : 0 < v.k := by rw [hk]; exact zero_lt_one
  have g : EndData f l l r :=
    ⟨h.toParBase,h.lo,h.hi,v.edge_zero h hp,hk,inc,fun {_i _j} k e => f.high_total h hp k e⟩
  rcases m.he with he | he
  · exact g.zero_impossible he
  · obtain ⟨a,b,p,p₀⟩ := f.sample_P
    obtain ⟨c,d,q,q₀⟩ := f.sample_Q
    exact f.dry_bad h hk he p q p₀ q₀ (inc p q (p₀.trans_le (le_abs_self a)) q₀)
      (fun {_i _j} k e => g.dry he k e)

theorem final_edge_plus (f : v.Frame) (h : m.ParEdge l r) (hk : v.k = 1)
    (inc : ∀ {a b c d : ℝ}, f.Regular a b → f.Regular c d → |b| < |a| → |c| < |d| →
      v.PQPlus f.F a b c d) : False := by
  have hp : 0 < v.k := by rw [hk]; exact zero_lt_one
  have g : Directed f l l r true :=
    ⟨h.toParBase,h.lo,h.hi,v.edge_zero h hp,hk,inc,fun {_i _j} k e => f.high_total h hp k e⟩
  rcases m.he with he | he
  · exact g.zero_impossible he
  · obtain ⟨a,b,p,p₀⟩ := f.sample_P
    obtain ⟨c,d,q,q₀⟩ := f.sample_Q
    exact f.dry_bad_plus h hk he p q p₀ q₀ (inc p q (p₀.trans_le (le_abs_self a)) q₀)
      (fun {_i _j} k e => g.dry he k e)

end MaxFive.Twin.Vert.Frame
end
end

/- VertNegSite -/
section
noncomputable section
namespace MaxFive.Twin.Vert

variable {m : Twin} (v : m.Vert) {l r a b : ℝ}

theorem low_rev_g_neg (hn : v.k < 0) (hd : max |a| |b| < 1) :
    m.u.g (-(v.low a b)) = max |a| |b| - 1 := by
  have e := v.flip.g_rev (by rw [v.flip_k];exact neg_pos.mpr hn) hd
  rw [v.flip_pt] at e
  change -m.u.g (-(v.low a b)) = 1 - max |a| |b| at e
  linarith only [e]

theorem low_g_neg_one (hk : v.k = -1) (ha : v.C.α = 1) (hd : max |a| |b| < 1) :
    m.u.g (v.low a b) = max |a| |b| + a := by
  have e := v.odd_g a b (-1)
  rw [hk,H,ha,v.C.beta_zero ha] at e
  have p := v.low_rev_g_neg (by rw [hk];norm_num) hd
  unfold low at p ⊢
  linarith only [e,p]

theorem low_ap_neg_one (hk : v.k = -1) (ha : v.C.α = 1) (hd : max |a| |b| < 1) :
    m.Ap (v.low a b) = -a := by
  have e := v.ap_pt_neg (by rw [hk];norm_num) a b (-1)
  have p := v.low_g_neg_one hk ha hd
  unfold low at p ⊢
  linarith only [e,p]

theorem low_rev_ap_neg (hn : v.k < 0) (hd : max |a| |b| < 1) :
    m.Ap (-(v.low a b)) = 1 := by
  have e := v.face.peak_on (m.W.neg_mem (v.low_mem a b))
  rw [low,v.peak_rev,neg_neg,max_eq_right hd.le,rel_of_nonpos (v.g_rev_neg hn hd).le,add_zero] at e
  exact e.symm

theorem low_g_nonneg (hk : v.k = -1) (ha : v.C.α = 1) (hd : max |a| |b| < 1) :
    0 ≤ m.u.g (v.low a b) := by
  rw [v.low_g_neg_one hk ha hd]
  linarith only [neg_le_abs a,le_max_left |a| |b|]

theorem low_g_closed (hk : v.k = -1) (ha : v.C.α = 1) (hd : max |a| |b| < 1)
    (p : |b| ≤ -a) : m.u.g (v.low a b) = 0 := by
  rw [v.low_g_neg_one hk ha hd,abs_of_nonpos (show a ≤ 0 by linarith only [abs_nonneg b,p]),
    max_eq_left p,neg_add_cancel]

theorem low_g_open (hk : v.k = -1) (ha : v.C.α = 1) (hd : max |a| |b| < 1)
    (p : -a < |b|) : 0 < m.u.g (v.low a b) := by
  rw [v.low_g_neg_one hk ha hd]
  linarith only [p,le_max_right |a| |b|]

namespace Frame
variable {v} (f : v.Frame)

theorem neg_edge_low (h : m.ParEdge l r) (hk : v.k = -1) (ha : v.C.α = 1)
    (e : f.Regular a b) (p : -a < |b|) : f.F.AtBit (v.low a b) 1 :=
  ⟨e.2.1,.inr ⟨rfl,v.low_g_open hk ha (f.reg_lt e) p⟩,v.edge_pt_zero h (f.reg_lt e)⟩

theorem neg_edge_high (h : m.ParEdge l r) (hn : v.k < 0)
    (e : f.Regular a b) : f.F.AtBit (-(v.low a b)) 0 :=
  ⟨e.2.1.neg,.inl ⟨rfl,v.g_rev_neg hn (f.reg_lt e)⟩,v.edge_rev_zero h (f.reg_lt e)⟩

end Frame
end MaxFive.Twin.Vert
end
end

/- ParDupNegBase -/
section
noncomputable section
open Filter
open scoped Topology

namespace MaxFive.Twin.Vert.Frame
variable {m : Twin} {v : m.Vert} (f : v.Frame) {a b : ℝ}

/-- On the common tangent plane the first input has a linear jet at any regular
point. The two absolute values therefore cannot tie. -/
lemma neg_notie (hk : v.k = -1) (ha : v.C.α = 1) (e : f.Regular a b) :
    |a| ≠ |b| := by
  intro he
  have j := f.F.u.jet e.2.1.u
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have sm : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1-|a| :=
    (eventually_lt_nhds (sub_pos.mpr (max_lt_iff.mp (f.reg_lt e)).1)).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨t,ht,hs,hp,hn⟩ := (pos.and (sm.and ((j (v.tan 1 0)).and (j (-(v.tan 1 0)))))).exists
  have h₁ : max |a+t| |b| < 1 := max_lt
    ((abs_add_le a t).trans_lt (by rw [abs_of_pos ht];linarith only [hs]))
    (max_lt_iff.mp (f.reg_lt e)).2
  have h₂ : max |a+ -t| |b| < 1 := max_lt
    ((abs_add_le a (-t)).trans_lt (by rw [abs_neg,abs_of_pos ht];linarith only [hs]))
    (max_lt_iff.mp (f.reg_lt e)).2
  have jp : v.low a b + t • v.tan 1 0 = v.low (a+t) b := by
    simp only [mul_one,mul_zero,low,tan,v.pt_smul,v.pt_add,add_zero]
  have jn : v.low a b + t • (-(v.tan 1 0)) = v.low (a+ -t) b := by
    rw [smul_neg,← neg_smul]
    simp only [mul_one,mul_zero,low,tan,v.pt_smul,v.pt_add,add_zero]
  have d := f.F.u.d_sum (v.low a b) (v.tan 1 0)
  rw [f.F.u.core.on_subspace (v.tan_mem 1 0),mul_zero] at d
  have s : m.u.g (v.low (a+t) b) + m.u.g (v.low (a+ -t) b) = 2*m.u.g (v.low a b) := by
    rw [← jp,← jn,hp,hn]
    linear_combination t*d
  rw [v.low_g_neg_one hk ha h₁,v.low_g_neg_one hk ha h₂,v.low_g_neg_one hk ha (f.reg_lt e),
    max_eq_right he.le] at s
  rcases le_total 0 a with h|h
  · rw [abs_of_nonneg h] at he
    linarith only [ht,s,he,le_abs_self (a+t),le_max_left |a+t| |b|,le_max_right |a+ -t| |b|]
  rw [abs_of_nonpos h] at he
  linarith only [ht,s,he,neg_le_abs (a+ -t),le_max_left |a+ -t| |b|,le_max_right |a+t| |b|]

lemma neg_kernel (L : Form X) :
    ∃ a b, f.Small a b ∧ 0 < max |a| |b| ∧ L (v.tan a b) = 0 := by
  have ex : ∃ x y, 0 < max |x| |y| ∧ L (v.tan x y) = 0 := by
    by_cases h : L (v.tan 1 0) = 0
    · exact ⟨1,0,by norm_num,h⟩
    refine ⟨-L (v.tan 0 1), L (v.tan 1 0),
      (abs_pos.mpr h).trans_le (le_max_right _ _),?_⟩
    rw [v.tan_lin (-L (v.tan 0 1)) (L (v.tan 1 0)),map_add,map_smul,map_smul,
      smul_eq_mul,smul_eq_mul]
    ring
  obtain ⟨x,y,hd,hzero⟩ := ex
  let t := (f.δ/2)/(max |x| |y|)
  have ht : 0 < t := div_pos (half_pos f.pos) hd
  have h : max |t*x| |t*y| = f.δ/2 := by
    rw [abs_mul,abs_mul,abs_of_pos ht,← mul_max_of_nonneg _ _ ht.le]
    exact div_mul_cancel₀ _ hd.ne'
  refine ⟨t*x,t*y,?_,?_,?_⟩
  · rw [Small,h];exact half_lt_self f.pos
  · rw [h];exact half_pos f.pos
  rw [← v.tan_smul,map_smul,hzero,smul_zero]

private lemma down_order {x z y w k u p i : ℝ} (hi : i = 0 ∨ i = 1)
    (hx : x ≤ z)
    (r : rel (x-k) + rel (-x) + u = rel (z-k) + rel (-z) + p)
    (s : y - w = x - z + (rel (-x) - rel (-z)) + i*(u-p)) : y ≤ w := by
  rcases hi with h|h
  · rw [h,zero_mul] at s
    have b := rel_sub_le_rel_sub (-x) (-z)
    rw [rel_of_nonneg (by linarith only [hx] : 0 ≤ -x - -z)] at b
    linarith only [s,b]
  rw [h,one_mul] at s
  have b := rel_sub_le_rel_sub (z-k) (x-k)
  rw [rel_of_nonneg (by linarith only [hx] : 0 ≤ z-k-(x-k))] at b
  linarith only [r,s,b]

/-- Constancy of the descending losses from the physical slope relation. -/
lemma neg_down_equal {x z y w k u p i : ℝ} (hi : i = 0 ∨ i = 1)
    (r : rel (x-k) + rel (-x) + u = rel (z-k) + rel (-z) + p)
    (s : y - w = x - z + (rel (-x) - rel (-z)) + i*(u-p))
    (t : rel (-x) + rel (-y) = rel (-z) + rel (-w)) : rel (-x) = rel (-z) := by
  rcases le_total x z with h|h
  · have b := down_order hi h r s
    have c : rel (-w) ≤ rel (-y) := max_le_max le_rfl (neg_le_neg b)
    have d : rel (-z) ≤ rel (-x) := max_le_max le_rfl (neg_le_neg h)
    linarith only [c,d,t]
  have b := down_order hi h r.symm
    (show w - y = z - x + (rel (-z) - rel (-x)) + i*(p-u) by linear_combination -s)
  have c : rel (-y) ≤ rel (-w) := max_le_max le_rfl (neg_le_neg b)
  have d : rel (-x) ≤ rel (-z) := max_le_max le_rfl (neg_le_neg h)
  linarith only [c,d,t]

end MaxFive.Twin.Vert.Frame
end
end

/- VertNegData -/
section
noncomputable section
namespace MaxFive.Twin.Vert.Frame

variable {m : Twin} {v : m.Vert} (f : v.Frame) {a b c d : ℝ}

def NegConst (r : ℝ) : Prop := ∀ {a b c d : ℝ}, f.Regular a b → f.Regular c d →
  f.F.parX r (v.low a b) v.y = f.F.parX r (v.low c d) v.y

structure NegCarrier (r : ℝ) (L : Form X) {U : X → ℝ} (p : Profile m.W U) (V : X → ℝ) :
    Prop where
  zero : U v.C.Z = 0
  val : ∀ {a b}, f.Regular a b → U (-(v.low a b)) = rel (L (v.tan a b))
  same : ∀ {a b c d}, f.Regular a b → f.Regular c d → 0 < L (v.tan a b)*L (v.tan c d) →
    f.F.parX r (v.low a b) v.y = f.F.parX r (v.low c d) v.y ∧
      p.d (v.low a b) v.y = p.d (v.low c d) v.y
  flat : (∀ a b, L (v.tan a b) = 0) → V v.C.Z = 0

theorem neg_r_pair (r : ℝ) (e : f.Regular a b) (e' : f.Regular c d) :
    f.F.parX r (v.low a b) v.y + f.F.parX r (v.low (-a) (-b)) v.y =
      f.F.parX r (v.low c d) v.y + f.F.parX r (v.low (-c) (-d)) v.y := by
  have u := f.v_sum e
  have w := f.v_sum e'
  unfold Field.parX
  unfold Profile.d at u w
  linarith only [u,w]

theorem neg_r_high (r : ℝ) (e : f.Regular a b) :
    f.F.parX r (v.low a b) v.y + f.F.parX r (-(v.low a b)) v.y =
      1 + (2*f.F.v.K v.y+r) := by
  rw [Field.parX,Field.parX,f.F.v.Q_neg e.2.1.v]
  ring

theorem neg_r_y (r : ℝ) (z : X) :
    f.F.parY r z v.y = 2*f.F.v.K v.y+r - f.F.parX r z v.y := by
  rw [Field.parX,Field.parY]
  ring

end MaxFive.Twin.Vert.Frame
end
end

/- VertNegCost -/
section
noncomputable section
namespace MaxFive.Twin.Vert.Frame
open ParSlope

variable {m : Twin} {v : m.Vert} (f : v.Frame) {l r a b c d : ℝ}

theorem neg_high_bound (h : m.ParEdge l r) (hk : v.k = -1) (e : f.Regular a b) :
    l ≤ f.F.parX r (-(v.low a b)) v.y ∧ f.F.parY r (-(v.low a b)) v.y < r := by
  have g := f.neg_edge_high h (by rw [hk];norm_num) e
  have q := f.F.par_nonneg h.toParBase g.good v.y
  have p := f.F.par_nonneg h.toParBase g.good (-v.y)
  rw [f.F.bit_balance h.toParBase g,v.y_b,mul_one,mul_zero,sub_zero,
    f.F.par_rise h.toParBase v.y_b] at q
  rw [f.F.bit_balance h.toParBase g,map_neg,v.y_b,mul_neg_one,mul_zero,sub_zero,
    f.F.par_fall h.toParBase v.y_b] at p
  have i : 0 < f.F.parX r (-(v.low a b)) v.y := rise_pos (by linarith only [q,h.lo])
  rw [rise_min i] at q
  exact ⟨(show l ≤ min r (f.F.parX r (-(v.low a b)) v.y) by linarith only [q]).trans
    (min_le_right _ _),rise_lt h.pos (by linarith only [p,h.hi])⟩

theorem neg_T_cost (h : m.ParEdge l r) (hk : v.k = -1) (hs : m.v.s = 1) (e : f.Regular a b) :
    f.F.t.loss (-(v.low a b)) v.y + f.F.t.loss (-(v.low a b)) (-v.y) =
      2*f.F.parK v.y + f.F.parX r (-(v.low a b)) v.y ∧
    f.F.t.loss (-(v.low a b)) (-v.y) = f.F.ap (-(v.low a b)) (-v.y) := by
  have g := f.neg_edge_high h (by rw [hk];norm_num) e
  obtain ⟨x,y⟩ := f.neg_high_bound h hk e
  rw [Field.parY] at y
  let z := -(v.low a b)
  have u : f.F.v.d z v.y = f.F.parX r z v.y := by
    rw [Field.parX,f.F.par_vd h.toParBase v.y_b,hs]
    ring
  have w : f.F.v.d z (-v.y) ≤ 0 := by
    rw [f.F.par_vd_neg h.toParBase v.y_b,hs]
    unfold z
    linarith only [y]
  have a₁ : peakJet z v.y = 0 := v.peak_rev_zero (f.reg_lt e)
  have a₂ : peakJet z (-v.y) = 0 := v.peak_rev_zero_neg (f.reg_lt e)
  rw [f.F.bit_plus h.toParBase g,u,rel_of_nonneg (h.lo.le.trans x),zero_mul,hs] at a₁
  rw [f.F.bit_plus h.toParBase g,rel_of_nonpos w,zero_mul] at a₂
  constructor <;> linarith only [a₁,a₂,f.F.par_ap_sum z v.y]

theorem neg_N_cost (h : m.ParEdge l r) (hk : v.k = -1) (hs : m.v.s = -1) (e : f.Regular a b) :
    f.F.n.loss (-(v.low a b)) v.y + f.F.n.loss (-(v.low a b)) (-v.y) =
      -2*f.F.parK v.y + f.F.parX r (-(v.low a b)) v.y ∧
    f.F.n.loss (-(v.low a b)) (-v.y) = -f.F.am (-(v.low a b)) (-v.y) := by
  have g := f.neg_edge_high h (by rw [hk];norm_num) e
  obtain ⟨x,y⟩ := f.neg_high_bound h hk e
  rw [Field.parY] at y
  let z := -(v.low a b)
  have u : f.F.v.d z v.y - m.v.delta v.y = f.F.parX r z v.y := by
    rw [Field.parX,f.F.par_vminus h.toParBase v.y_b,hs]
    ring
  have w : f.F.v.d z (-v.y) - m.v.delta (-v.y) ≤ 0 := by
    rw [f.F.par_vminus_neg h.toParBase v.y_b,hs]
    unfold z
    linarith only [y]
  have a₁ : peakJet z v.y = 0 := v.peak_rev_zero (f.reg_lt e)
  have a₂ : peakJet z (-v.y) = 0 := v.peak_rev_zero_neg (f.reg_lt e)
  rw [f.F.bit_minus h.toParBase g,u,rel_of_nonneg (h.lo.le.trans x),zero_mul,hs] at a₁
  rw [f.F.bit_minus h.toParBase g,rel_of_nonpos w,zero_mul] at a₂
  constructor <;> linarith only [a₁,a₂,f.F.par_am_sum z v.y]

theorem neg_T_sum (h : m.ParEdge l r) (hk : v.k = -1) (hs : m.v.s = 1)
    (e : f.Regular a b) (e' : f.Regular c d) :
    f.F.t.loss (-(v.low a b)) v.y + f.F.t.loss (-(v.low a b)) (-v.y) +
      f.F.parX r (v.low a b) v.y =
    f.F.t.loss (-(v.low c d)) v.y + f.F.t.loss (-(v.low c d)) (-v.y) +
      f.F.parX r (v.low c d) v.y := by
  linarith only [(f.neg_T_cost h hk hs e).1,(f.neg_T_cost h hk hs e').1,
    f.neg_r_high r e,f.neg_r_high r e']

theorem neg_N_sum (h : m.ParEdge l r) (hk : v.k = -1) (hs : m.v.s = -1)
    (e : f.Regular a b) (e' : f.Regular c d) :
    f.F.n.loss (-(v.low a b)) v.y + f.F.n.loss (-(v.low a b)) (-v.y) +
      f.F.parX r (v.low a b) v.y =
    f.F.n.loss (-(v.low c d)) v.y + f.F.n.loss (-(v.low c d)) (-v.y) +
      f.F.parX r (v.low c d) v.y := by
  linarith only [(f.neg_N_cost h hk hs e).1,(f.neg_N_cost h hk hs e').1,
    f.neg_r_high r e,f.neg_r_high r e']

theorem neg_am_pair (e : f.Regular a b) (e' : f.Regular c d) :
    f.F.am (-(v.low a b)) (-v.y) + f.F.am (-(v.low (-a) (-b))) (-v.y) =
      f.F.am (-(v.low c d)) (-v.y) + f.F.am (-(v.low (-c) (-d))) (-v.y) := by
  linarith only [f.am_equal e e',f.F.am_indep e.2.1 e'.2.1 (-v.y),
    f.F.am_indep e.2.2 e'.2.2 (-v.y)]

theorem neg_ap_pair (e : f.Regular a b) (e' : f.Regular c d) :
    f.F.ap (-(v.low a b)) (-v.y) + f.F.ap (-(v.low (-a) (-b))) (-v.y) =
      f.F.ap (-(v.low c d)) (-v.y) + f.F.ap (-(v.low (-c) (-d))) (-v.y) := by
  linarith only [f.neg_am_pair e e',f.F.par_ap_sub e.2.1.neg (-v.y),
    f.F.par_ap_sub e.2.2.neg (-v.y),f.F.par_ap_sub e'.2.1.neg (-v.y),
    f.F.par_ap_sub e'.2.2.neg (-v.y)]

end MaxFive.Twin.Vert.Frame
end
end

/- ParDupNegHigh -/
section
noncomputable section
namespace MaxFive.Twin.Vert.Frame

variable {m : Twin} {v : m.Vert} (f : v.Frame) {a b c d l r : ℝ}
  (h : m.ParEdge l r) (hk : v.k = -1) (hs : m.v.s = -1)

private lemma up_loss {z : X} (hz : m.N z = 0) :
    f.F.n.loss z v.y = rel (f.F.n.d z (-v.y) - 2*f.F.n.K v.y) := by
  rw [f.F.n.loss_at hz]
  congr 1
  linarith only [f.F.n.d_sum z v.y]

include h hk

private lemma down_total (w : 2*f.F.v.K v.y+r ≤ 0) (e : f.Regular a b) :
    f.F.n.loss (-(v.low a b)) (-v.y) + f.F.t.loss (-(v.low a b)) (-v.y) = l := by
  have g := f.neg_edge_high h (by rw [hk]; norm_num) e
  have b₀ := (f.neg_high_bound h hk e).1
  have s : f.F.parY r (-(v.low a b)) v.y ≤ 0 := by
    rw [f.neg_r_y]
    linarith only [w,h.lo,b₀]
  have t := f.F.bit_balance h.toParBase g (-v.y)
  rw [f.F.par_fall h.toParBase v.y_b, ParSlope.rise,rel_of_nonpos s,
    rel_of_nonpos (sub_nonpos.mpr (s.trans h.pos.le)),map_neg,v.y_b,Field.total] at t
  linarith only [t]

include hs

private lemma down_slope (he : m.e = 0) (e : f.Regular a b) :
    f.F.t.d (-(v.low a b)) (-v.y) =
      f.F.n.d (-(v.low a b)) (-v.y) + f.F.n.loss (-(v.low a b)) (-v.y) +
        m.f * (f.F.parX r (v.low a b) v.y - (1+r)) - m.β (-v.y) := by
  have s : f.F.v.d (-(v.low a b)) (-v.y) - m.v.delta (-v.y) =
      f.F.parX r (v.low a b) v.y - (1+r) := by
    rw [f.F.par_vminus_neg h.toParBase v.y_b,hs,f.F.v.Q_neg e.2.1.v,Field.parX]
    ring
  have a₀ := (f.neg_N_cost h hk hs e).2
  rw [Field.am,s,he,hs] at a₀
  linarith only [a₀]

private lemma down_same (he : m.e = 0) (w : 2*f.F.v.K v.y+r ≤ 0)
    (e : f.Regular a b) (k : f.Regular c d)
    (u : m.N (-(v.low a b)) = 0) (u' : m.N (-(v.low c d)) = 0)
    (p : m.T (-(v.low a b)) = 0) (p' : m.T (-(v.low c d)) = 0) :
    f.F.n.loss (-(v.low a b)) (-v.y) = f.F.n.loss (-(v.low c d)) (-v.y) := by
  have t := (f.down_total h hk w e).trans (f.down_total h hk w k).symm
  have s := f.neg_N_sum h hk hs e k
  rw [f.up_loss u,f.up_loss u',f.F.n.loss_at u,f.F.n.loss_at u'] at s
  rw [f.F.n.loss_at u,f.F.n.loss_at u',f.F.t.loss_at p,f.F.t.loss_at p'] at t
  rw [f.F.n.loss_at u,f.F.n.loss_at u']
  refine neg_down_equal m.hf s ?_ t
  rw [f.down_slope h hk hs he e,f.down_slope h hk hs he k,
    f.F.n.loss_at u,f.F.n.loss_at u']
  ring

/-- Two different rising slopes force the same descending derivative for T.
It suffices to compare the two directions used in the final contradiction. -/
lemma neg_t_descend (he : m.e = 0) (w : 2*f.F.v.K v.y+r ≤ 0)
    (e : f.Regular a b) (k : f.Regular c d)
    (u : m.N (-(v.low a b)) = 0) (u' : m.N (-(v.low c d)) = 0)
    (p : m.T (-(v.low a b)) = 0) (p' : m.T (-(v.low c d)) = 0)
    (ne : f.F.parX r (v.low a b) v.y ≠ f.F.parX r (v.low c d) v.y) :
    f.F.t.d (v.low a b) (-v.y) = f.F.t.d (v.low c d) (-v.y) := by
  have q := f.down_same h hk hs he w e k u u' p p'
  have g := h.nonneg (m.W.neg_mem e.2.1.mem)
  have g' := h.nonneg (m.W.neg_mem k.2.1.mem)
  have z : f.F.n.loss (-(v.low a b)) (-v.y) = 0 := by
    by_contra hz
    have j := (f.F.n.loss_nonneg g.2 (-v.y)).lt_of_ne (Ne.symm hz)
    have d₀ := (f.F.n.loss_pos g.2 j).2
    have d₁ := (f.F.n.loss_pos g'.2 (j.trans_eq q)).2
    have d₂ : f.F.n.d (-(v.low a b)) (-v.y) =
        f.F.n.d (-(v.low c d)) (-v.y) := by linarith only [q,d₀,d₁]
    have s := f.neg_N_sum h hk hs e k
    rw [f.up_loss u,f.up_loss u',d₂,q] at s
    exact ne (add_left_cancel s)
  have x : f.F.t.loss (-(v.low a b)) (-v.y) = l := by
    linarith only [z,f.down_total h hk w e]
  have y : f.F.t.loss (-(v.low c d)) (-v.y) = l := by
    linarith only [z,q,f.down_total h hk w k]
  have d₀ := (f.F.t.loss_pos g.1 (h.lo.trans_eq x.symm)).2
  have d₁ := (f.F.t.loss_pos g'.1 (h.lo.trans_eq y.symm)).2
  linarith only [x,y,d₀,d₁,f.F.t.d_pair e.2.1.t (-v.y),f.F.t.d_pair k.2.1.t (-v.y)]

end MaxFive.Twin.Vert.Frame
end
end

/- VertNegBase -/
section
noncomputable section
namespace MaxFive.Twin.Field
open ParSlope

variable {m : Twin} (F : m.Field m.W) {l r : ℝ} {z y : X}

/-- The selected second input is strictly negative in the descending direction,
including at a zero of the first input. -/
theorem edge_fall (h : m.ParEdge l r) (k : F.Good z) (hz : m.v.g z = 0)
    (hy : m.v.b y = 1) : F.parY r z y < r := by
  have e := F.par_nonneg h.toParBase k (-y)
  rw [F.par_balance h.toParBase k hz,F.par_fall h.toParBase hy,map_neg,hy,h.delta_u,
    map_neg,hy,mul_neg_one] at e
  have q := weak_bound (m.u.g z) (F.u.d z (-y)) (-l)
  rw [rel_of_nonpos (neg_nonpos.mpr h.lo.le)] at q
  apply rise_lt h.pos
  linarith only [e,q,h.hi]

theorem edge_fall_t (h : m.ParEdge l r) (k : F.Good z) (hz : m.v.g z = 0)
    (hy : m.v.b y = 1) (hs : m.v.s = 1) : F.v.d z (-y) < 0 := by
  have e := F.edge_fall h k hz hy
  rw [parY] at e
  rw [F.par_vd_neg h.toParBase hy,hs]
  linarith only [e]

theorem edge_fall_n (h : m.ParEdge l r) (k : F.Good z) (hz : m.v.g z = 0)
    (hy : m.v.b y = 1) (hs : m.v.s = -1) : F.edgeY z (-y) < 0 := by
  have e := F.edge_fall h k hz hy
  rw [parY] at e
  rw [edgeY,F.par_vminus_neg h.toParBase hy,hs]
  linarith only [e]

theorem edge_fall_on (h : m.ParEdge l r) (k : F.AtBit z 1) (hy : m.v.b y = 1) :
    F.parY r z y ≤ 0 ∧ F.t.loss z (-y) = 0 ∧ F.n.loss z (-y) = 0 := by
  have e := F.bit_balance h.toParBase k (-y)
  rw [F.par_fall h.toParBase hy,rise_rel (F.edge_fall h k.good k.zero hy),
    mul_one,sub_self,neg_zero,zero_mul,total] at e
  have p := F.par_p_nonneg h.toParBase k.good (-y)
  have q := F.par_q_nonneg h.toParBase k.good (-y)
  have u := rel_nonneg (F.parY r z y)
  refine ⟨?_,?_,?_⟩
  · linarith only [p,q,e,le_rel (F.parY r z y)]
  · linarith only [p,q,u,e]
  linarith only [p,q,u,e]

theorem edge_down_eq (h : m.ParEdge l r) (k : F.AtBit z 1) (hy : m.v.b y = 1) :
    peakJet z (-y) = F.edgeA z (-y) := by
  obtain ⟨e,p,_⟩ := F.edge_fall_on h k hy
  rw [parY] at e
  have hv : F.v.d z (-y) ≤ 0 := by
    rw [F.par_vd_neg h.toParBase hy]
    rcases m.v.sign with g|g <;> rw [g] <;> linarith only [e,h.pos]
  rw [F.bit_plus h.toParBase k,p,one_mul,rel_of_nonpos hv,mul_zero,add_zero,sub_zero,edgeA]

theorem edge_down_le (h : m.ParEdge l r) (k : F.Good z) (hz : m.v.g z = 0)
    (hy : m.v.b y = 1) (hu : 0 ≤ m.u.g z) : F.edgeA z (-y) ≤ peakJet z (-y) := by
  have e := F.par_minus h.toParBase k hz (-y)
  have a := F.par_ap_sub k (-y)
  rw [h.D] at a
  have i := F.par_q_nonneg h.toParBase k (-y)
  have j : F.u.d z (-y) - m.u.delta (-y) ≤
      relJet (m.u.g z) (F.u.d z (-y) - m.u.delta (-y)) := by
    rcases hu.eq_or_lt with q|q
    · rw [← q,relJet_zero];exact le_rel _
    rw [relJet_pos q]
  have s : 0 ≤ m.v.s * rel (F.v.d z (-y) - m.v.delta (-y)) := by
    rcases m.v.sign with hs|hs
    · rw [hs,one_mul];exact rel_nonneg _
    change 0 ≤ m.v.s * rel (F.edgeY z (-y))
    rw [rel_of_nonpos (F.edge_fall_n h k hz hy hs).le,mul_zero]
  rw [edgeA]
  linarith only [e,a,i,j,s,h.delta_u (-y)]

end MaxFive.Twin.Field
end
end

/- VertNegSlopes -/
section
noncomputable section
namespace MaxFive.Twin.Vert
variable {m : Twin} {v : m.Vert}

def negTau (v : m.Vert) := -2*v.d

namespace Frame
variable (f : v.Frame) {l r a b : ℝ}

def edgeC := 2*(f.F.parK v.y + f.F.u.K v.y)
def edgeDiff (z y : X) := peakJet z y - f.F.edgeA z y

theorem neg_open_slope (h : m.ParEdge l r) (hk : v.k = -1) (ha : v.C.α = 1)
    (e : f.Regular a b) (p : -a < |b|) : f.edgeDiff (v.low a b) (-v.y) = 0 :=
  sub_eq_zero.mpr (f.F.edge_down_eq h (f.neg_edge_low h hk ha e p) v.y_b)

theorem neg_diff_sum (hne : |a| ≠ |b|) :
    f.edgeDiff (v.low a b) v.y + f.edgeDiff (v.low a b) (-v.y) = -f.edgeC := by
  have q : peakJet (v.low a b) v.y + peakJet (v.low a b) (-v.y) = 0 := by
    rw [low]
    rcases lt_or_gt_of_ne hne with p|p
    · rw [v.peak_Q p,v.peak_Q_neg p,add_zero]
    rw [v.peak_P p,v.peak_P_neg p,add_neg_cancel]
  rw [edgeDiff,edgeDiff,edgeC,Field.edgeA,Field.edgeA]
  linarith only [q,f.F.par_ap_sum (v.low a b) v.y,f.F.u.d_sum (v.low a b) v.y]

/-- Compare the two opposite tangential points with a pair from the other
winning sector.  This needs no extension beyond regular points. -/
theorem neg_pair_zero (h : m.ParEdge l r) (hk : v.k = -1) (ha : v.C.α = 1)
    (e : f.Regular a b) :
    f.F.edgeA (v.low a b) (-v.y) + f.F.edgeA (v.low (-a) (-b)) (-v.y) = 0 := by
  obtain ⟨c,d,k,q⟩ := f.sample_Q
  have q' : |-c| < |-d| := by simpa only [abs_neg] using q
  have aux {x y : ℝ} (re : f.Regular x y) (eq : |x| < |y|) :
      f.F.edgeA (v.low x y) (-v.y) = 0 :=
    (f.F.edge_down_eq h (f.neg_edge_low h hk ha re ((neg_le_abs x).trans_lt eq)) v.y_b).symm.trans
      (v.peak_Q_neg eq)
  have u := pair_deriv ((f.u_sum e).trans (f.u_sum k).symm)
  have b₁ := aux k q
  have b₂ := aux (f.regular_neg k) q'
  unfold Field.edgeA at b₁ b₂ ⊢
  linarith only [b₁,b₂,u,f.ap_equal e k]

theorem neg_closed_slope (h : m.ParEdge l r) (hk : v.k = -1) (ha : v.C.α = 1)
    (e : f.Regular a b) (p : |b| < -a) :
    f.edgeDiff (v.low a b) (-v.y) = v.negTau := by
  have q : |b| < |a| := p.trans_le (neg_le_abs a)
  have q' : |-b| < |-a| := by simpa only [abs_neg] using q
  have i := f.neg_open_slope h hk ha (f.regular_neg e)
    (by rw [neg_neg,abs_neg];linarith only [p,abs_nonneg b])
  have m₀ : peakJet (v.low a b) (-v.y) = -v.d := v.peak_P_neg q
  have m₁ : peakJet (v.low (-a) (-b)) (-v.y) = -v.d := v.peak_P_neg q'
  rw [edgeDiff,m₁] at i
  rw [edgeDiff,m₀,negTau]
  linarith only [i,f.neg_pair_zero h hk ha e]

include f in
theorem neg_tau_pos (h : m.ParEdge l r) (hk : v.k = -1) (ha : v.C.α = 1) :
    0 < v.negTau := by
  obtain ⟨a,b,e,p⟩ := f.sample_P
  have k := f.regular_neg e
  have s := f.neg_closed_slope h hk ha k (by simpa only [abs_neg,neg_neg] using p)
  have t := f.F.edge_down_le h k.2.1 (v.edge_pt_zero h (f.reg_lt k))
    v.y_b (v.low_g_nonneg hk ha (f.reg_lt k))
  have nonneg : 0 ≤ v.negTau := (sub_nonneg.mpr t).trans_eq s
  exact nonneg.lt_of_ne (Ne.symm (mul_ne_zero (by norm_num) v.d_ne))

theorem neg_open_diff (h : m.ParEdge l r) (hk : v.k = -1) (ha : v.C.α = 1)
    (e : f.Regular a b) (p : -a < |b|) (hne : |a| ≠ |b|) :
    f.edgeDiff (v.low a b) v.y = -f.edgeC ∧ f.edgeDiff (v.low a b) (-v.y) = 0 := by
  have k := f.neg_open_slope h hk ha e p
  exact ⟨by linarith only [f.neg_diff_sum hne,k],k⟩

theorem neg_closed_diff (h : m.ParEdge l r) (hk : v.k = -1) (ha : v.C.α = 1)
    (e : f.Regular a b) (p : |b| < -a) :
    f.edgeDiff (v.low a b) v.y = -f.edgeC - v.negTau ∧
      f.edgeDiff (v.low a b) (-v.y) = v.negTau := by
  have k := f.neg_closed_slope h hk ha e p
  have u := f.neg_diff_sum (p.trans_le (neg_le_abs a)).ne'
  exact ⟨by linarith only [u,k],k⟩

end Frame
end MaxFive.Twin.Vert
end
end

/- BorderOppPosPush -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.Vert.Frame

variable {m : Twin} {v : m.Vert} {f : v.Frame} {l r a b c d : ℝ}

lemma neg_sample_Q (f : v.Frame) (L : Form X) (h : ¬∀ a b, L (v.tan a b) = 0) :
    ∃ a b, f.Regular a b ∧ |a| < |b| ∧ 0 < L (v.tan a b) := by
  by_contra! k
  obtain ⟨i,j,e,q⟩ := f.sample_Q
  apply h
  apply sample_vanish e L
  have w : ∀ᶠ z : ℝ × ℝ in 𝓝 (i,j), |z.1| < |z.2| :=
    continuous_fst.abs.continuousAt.eventually_lt continuous_snd.abs.continuousAt q
  filter_upwards [w] with z hz
  intro r
  have s := k (-z.1) (-z.2) (f.regular_neg r) (by simpa only [abs_neg] using hz)
  rw [← v.tan_neg,map_neg,neg_nonpos] at s
  exact le_antisymm (k _ _ r hz) s

lemma neg_sample_closed (f : v.Frame) (L : Form X) (h : ¬∀ a b, L (v.tan a b) = 0) :
    ∃ a b, f.Regular a b ∧ |b| < -a ∧ L (v.tan a b) ≠ 0 := by
  by_contra! k
  obtain ⟨i,j,e,p⟩ := f.sample_P
  apply h
  apply sample_vanish (f.regular_neg e) L
  have w : ∀ᶠ z : ℝ × ℝ in 𝓝 (-i,-j), |z.2| < -z.1 :=
    continuous_snd.abs.continuousAt.eventually_lt continuous_fst.neg.continuousAt
      (by simpa only [neg_neg,abs_neg] using p)
  filter_upwards [w] with z hz
  exact fun r => k _ _ r hz

lemma neg_push (f : v.Frame) {g : X → ℝ} (p : Profile m.W g) (j : v.Germ p f.δ)
    (reg : ∀ {x}, f.F.Good x → GeneralPoint m.W p.S x)
    (nn : ∀ a b, 0 ≤ g (v.low a b)) {u : ℝ} (hu : 0 < u)
    (fix : ∀ {a b}, f.Regular a b → (|b| < a ∨ |a| < |b|) → p.loss (v.low a b) v.y = u)
    (e : f.Regular a b) (hp : |b| < a) :
    p.loss (v.low (-a) (-b)) v.y = u := by
  have t {x y : ℝ} (k : f.Regular x y) (s : |y| < x ∨ |x| < |y|) :
      g (v.low x y) = 0 ∧ p.d (v.low x y) v.y = -u := by
    have l := fix k s
    obtain ⟨m₁,m₂⟩ := p.loss_pos (nn x y) (hu.trans_eq l.symm)
    exact ⟨m₁,by linarith only [m₂,l]⟩
  have h : ∀ x y, j.L (v.tan x y) = 0 := by
    by_contra h
    obtain ⟨i,k,q,s,u⟩ := f.neg_sample_Q j.L h
    have w := (t q (.inr s)).1
    have z := (t (f.regular_neg q) (.inr (by simpa only [abs_neg] using s))).1
    linarith only [j.diff q.1,w,z,u]
  obtain ⟨i,k,q,s⟩ := f.sample_Q
  have q₁ := (t q (.inr s)).2
  have q₂ := (t (f.regular_neg q) (.inr (by simpa only [abs_neg] using s))).2
  obtain ⟨g₀,d₀⟩ := t e (.inl hp)
  have g₁ : g (v.low (-a) (-b)) = 0 := by linarith only [j.diff e.1,h a b,g₀]
  have d₁ : p.d (v.low (-a) (-b)) v.y = -u := by
    linarith only [j.sum q.1 (reg q.2.1) (reg q.2.2),j.sum e.1 (reg e.2.1) (reg e.2.2),d₀,q₁,q₂]
  rw [p.loss_at g₁,d₁,neg_neg,rel_of_nonneg hu.le]

end MaxFive.Twin.Vert.Frame
end
end

/- ParDupNegLow -/
section
noncomputable section
namespace MaxFive.Twin.Vert.Frame
variable {m : Twin} {v : m.Vert} (f : v.Frame) {a b l r : ℝ}
  (h : m.ParEdge l r) (hk : v.k = -1) (ha : v.C.α = 1) (hs : m.v.s = -1)

include h hk ha hs

omit hk ha in
private lemma east (z : X) :
    f.F.v.d z v.y - m.v.delta v.y = f.F.parX r z v.y := by
  rw [f.F.par_vminus h.toParBase v.y_b,hs,Field.parX]
  ring

lemma neg_open_q (e : f.Regular a b) (p : |b| < a ∨ |a| < |b|) :
    0 ≤ f.edgeC ∧ rel (f.F.parX r (v.low a b) v.y) =
      f.edgeC + f.F.n.loss (v.low a b) v.y := by
  have hp : -a < |b| ∧ |a| ≠ |b| := by
    rcases p with p|p
    · exact ⟨by linarith only [p,abs_nonneg b],(p.trans_le (le_abs_self a)).ne'⟩
    exact ⟨(neg_le_abs a).trans_lt p,p.ne⟩
  have k := f.neg_edge_low h hk ha e hp.1
  have q := (f.neg_open_diff h hk ha e hp.1 hp.2).1
  rw [edgeDiff,Field.edgeA] at q
  have t := f.F.bit_plus h.toParBase k v.y
  have n := f.F.bit_minus h.toParBase k v.y
  have d := f.F.par_ap_sub e.2.1 v.y
  rw [h.D,v.y_b] at d
  rw [hs,one_mul,neg_one_mul] at t
  rw [hs,one_mul,neg_one_mul,h.delta_u,v.y_b,f.east h hs] at n
  constructor
  · linarith only [q,t,f.F.par_p_nonneg h.toParBase e.2.1 v.y,
      rel_nonneg (f.F.v.d (v.low a b) v.y)]
  linarith only [q,n,d]

lemma neg_closed_q (e : f.Regular a b) (p : |b| < -a) :
    f.edgeC + v.negTau + f.F.n.loss (v.low a b) v.y ≤ rel (f.F.parX r (v.low a b) v.y) := by
  have q := (f.neg_closed_diff h hk ha e p).1
  rw [edgeDiff,Field.edgeA] at q
  have d := f.F.par_ap_sub e.2.1 v.y
  rw [h.D,v.y_b] at d
  have n := f.F.par_minus h.toParBase e.2.1
    (v.edge_pt_zero h (f.reg_lt e)) v.y
  rw [hs,neg_one_mul,v.low_g_closed hk ha (f.reg_lt e) p.le,relJet_zero,h.delta_u,
    v.y_b,f.east h hs] at n
  linarith only [q,n,d,le_rel (f.F.u.d (v.low a b) v.y - l*1)]

lemma neg_not_const : ¬f.NegConst r := by
  intro c
  obtain ⟨x,y,e,p⟩ := f.sample_P
  have k := f.regular_neg e
  have q := f.neg_closed_q h hk ha hs k (by simpa only [abs_neg,neg_neg] using p)
  rw [c k e] at q
  let u := rel (f.F.parX r (v.low x y) v.y) - f.edgeC
  have hu : 0 < u := by
    unfold u
    linarith only [q,f.neg_tau_pos h hk ha,f.F.par_q_nonneg h.toParBase k.2.1 v.y]
  have a₁ {a b} (e' : f.Regular a b) (p' : |b| < a ∨ |a| < |b|) :
      f.F.n.loss (v.low a b) v.y = u := by
    have w := (f.neg_open_q h hk ha hs e' p').2
    rw [c e' e] at w
    unfold u
    linarith only [w]
  have i := f.neg_push f.F.n f.n (fun k => k.n)
    (fun a b => (h.nonneg (v.low_mem a b)).2) hu a₁ e p
  unfold u at i
  linarith only [q,i,f.neg_tau_pos h hk ha]

omit hk ha hs in
lemma neg_low_pos (hn : 0 < m.N (-v.C.Z)) (e : f.Regular a b) :
    0 < m.N (v.low a b) := by
  refine ((h.nonneg e.2.1.mem).2).lt_of_ne fun he => ?_
  have k := f.n_center e.1 he.symm
  rw [v.low_zero] at k
  exact hn.ne' k

lemma neg_closed_r (e : f.Regular a b) (p : |b| < -a) :
    f.edgeC + v.negTau ≤ f.F.parX r (v.low a b) v.y := by
  have q := f.neg_closed_q h hk ha hs e p
  have k := f.regular_neg e
  have c := (f.neg_open_q h hk ha hs k (.inl (by simpa only [abs_neg] using p))).1
  have n := f.F.par_q_nonneg h.toParBase e.2.1 v.y
  rcases le_total 0 (f.F.parX r (v.low a b) v.y) with d|d
  · rw [rel_of_nonneg d] at q
    linarith only [n,q]
  rw [rel_of_nonpos d] at q
  linarith only [n,q,c,f.neg_tau_pos h hk ha]

lemma neg_zero_c (hn : 0 < m.N (-v.C.Z)) : f.edgeC = 0 := by
  obtain ⟨x,y,e,p⟩ := f.sample_P
  obtain ⟨i,j,k,q⟩ := f.sample_Q
  have c := (f.neg_open_q h hk ha hs e (.inl p)).1
  by_contra he
  have c' : 0 < f.edgeC := c.lt_of_ne (Ne.symm he)
  have u {a b} (g : f.Regular a b) (g' : |b| < a ∨ |a| < |b|) :
      f.F.parX r (v.low a b) v.y = f.edgeC := by
    have w := (f.neg_open_q h hk ha hs g g').2
    rw [f.F.n.loss_zero (f.neg_low_pos h hn g),add_zero] at w
    rcases le_total 0 (f.F.parX r (v.low a b) v.y) with d|d
    · rwa [rel_of_nonneg d] at w
    rw [rel_of_nonpos d] at w
    exact (c'.ne w).elim
  have g := f.neg_closed_r h hk ha hs (f.regular_neg e)
    (by simpa only [abs_neg,neg_neg] using p)
  have j₁ := u (f.regular_neg k) (.inr (by simpa only [abs_neg] using q))
  linarith only [f.neg_r_pair r e k,u e (.inl p),u k (.inr q),j₁,g,f.neg_tau_pos h hk ha]

lemma neg_Q_nonpos (hn : 0 < m.N (-v.C.Z)) (e : f.Regular a b) (q : |a| < |b|) :
    f.F.parX r (v.low a b) v.y ≤ 0 := by
  have w := (f.neg_open_q h hk ha hs e (.inr q)).2
  rw [f.F.n.loss_zero (f.neg_low_pos h hn e),f.neg_zero_c h hk ha hs hn,add_zero] at w
  exact (le_rel _).trans_eq w

lemma neg_lambda_nonpos (hn : 0 < m.N (-v.C.Z)) : 2*f.F.v.K v.y+r ≤ 0 := by
  obtain ⟨i,j,k,q⟩ := f.sample_Q
  have g := f.neg_edge_low h hk ha k ((neg_le_abs _).trans_lt q)
  have w := (f.F.edge_fall_on h g v.y_b).1
  rw [f.neg_r_y] at w
  linarith only [w,f.neg_Q_nonpos h hk ha hs hn k q]

lemma neg_closed_p (hn : 0 < m.N (-v.C.Z)) (e : f.Regular a b) (p : |b| < -a) :
    f.F.t.loss (v.low a b) (-v.y) = l := by
  have z : m.v.g (v.low a b) = 0 := v.edge_pt_zero h (f.reg_lt e)
  have u := v.low_g_closed hk ha (f.reg_lt e) p.le
  have n := f.neg_low_pos h hn e
  have g := Field.edge_minus h e.2.1 e.2.1.mem u z n (-v.y)
  rw [rel_of_nonpos (f.F.edge_fall_n h e.2.1 z v.y_b hs).le,mul_zero,add_zero] at g
  have w := f.neg_closed_slope h hk ha e p
  rw [edgeDiff] at w
  have s : 0 < f.F.edgeX (v.low a b) (-v.y) := by
    by_contra! s
    rw [rel_of_nonpos s] at g
    linarith only [g,w,f.neg_tau_pos h hk ha]
  have d : f.F.v.d (v.low a b) (-v.y) ≤ 0 := by
    have a₁ := f.neg_closed_r h hk ha hs e p
    rw [f.neg_zero_c h hk ha hs hn,Field.parX] at a₁
    rw [f.F.par_vd_neg h.toParBase v.y_b,hs]
    linarith only [a₁,f.neg_tau_pos h hk ha,f.neg_lambda_nonpos h hk ha hs hn]
  have a₂ := Field.edge_loss h e.2.1 e.2.1.mem u z n (-v.y)
  rw [rel_of_nonpos d,rel_of_nonpos (f.F.edge_fall_n h e.2.1 z v.y_b hs).le,
    rel_of_nonneg s.le,sub_zero,mul_zero,add_zero] at a₂
  rw [Field.edgeX,h.delta_u,map_neg,v.y_b] at s a₂
  rw [rel_of_nonneg (by linarith only [s,h.lo] :
    0 ≤ -f.F.u.d (v.low a b) (-v.y))] at a₂
  linarith only [a₂]

end MaxFive.Twin.Vert.Frame
end
end

/- VertNegLaw -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.Vert.Frame

variable {m : Twin} {v : m.Vert} {f : v.Frame} {r a b c d : ℝ}
variable {U V : X → ℝ} {p : Profile m.W U}

/-- The two possible choices of the tail obey the same identities on the
positive pole.  The first equality fixes the sum over the two normal directions;
the second fixes the sum for a pair of opposite tangential points. -/
structure NegLaw (f : v.Frame) (r : ℝ) {U : X → ℝ} (p : Profile m.W U) (V : X → ℝ) where
  sh : Shallow U
  germ : v.Germ p f.δ
  gen : ∀ {z}, f.F.Good z → GeneralPoint m.W p.S z
  pos : ∀ a b, 0 ≤ U (-(v.low a b))
  other : ∀ {a b}, f.Regular a b → V v.C.Z ≠ 0 → 0 < V (-(v.low a b))
  sum : ∀ {a b c d}, f.Regular a b → f.Regular c d →
    p.loss (-(v.low a b)) v.y + p.loss (-(v.low a b)) (-v.y) + f.F.parX r (v.low a b) v.y =
    p.loss (-(v.low c d)) v.y + p.loss (-(v.low c d)) (-v.y) + f.F.parX r (v.low c d) v.y
  pair : ∀ {a b c d}, f.Regular a b → f.Regular c d →
    p.loss (-(v.low a b)) (-v.y) + p.loss (-(v.low (-a) (-b))) (-v.y) =
    p.loss (-(v.low c d)) (-v.y) + p.loss (-(v.low (-c) (-d))) (-v.y)
  fixed : ∀ {a b c d}, f.Regular a b → f.Regular c d →
    0 < V (-(v.low a b)) → U (-(v.low a b)) = 0 →
    0 < V (-(v.low c d)) → U (-(v.low c d)) = 0 →
    p.loss (-(v.low a b)) v.y = p.loss (-(v.low c d)) v.y ∧
    p.loss (-(v.low a b)) (-v.y) = p.loss (-(v.low c d)) (-v.y)

namespace NegLaw
variable (A : f.NegLaw r p V)

def form : Form X := A.germ.L - (2:ℝ) • A.sh.oddForm

theorem form_apply (e : f.Regular a b) :
    A.form (v.tan a b) = U (-(v.low a b)) - U (-(v.low (-a) (-b))) := by
  have q : A.sh.oddForm (v.low a b) - A.sh.oddForm (v.low (-a) (-b)) =
      2*A.sh.oddForm (v.tan a b) := by
    rw [v.low_lin_neg,v.low_lin a b,map_add,map_sub]
    ring
  rw [form,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
  linarith only [A.germ.diff e.1,A.sh.oddForm_apply (v.low a b),
    A.sh.oddForm_apply (v.low (-a) (-b)),q]

def cost (v : m.Vert) (p : Profile m.W U) (a b : ℝ) :=
  p.loss (-(v.low a b)) v.y + p.loss (-(v.low a b)) (-v.y)

include A in
theorem cost_nonneg (a b : ℝ) : 0 ≤ cost v p a b := by
  exact add_nonneg (p.loss_nonneg (A.pos a b) _) (p.loss_nonneg (A.pos a b) _)

theorem dry (e : 0 < U (-(v.low a b))) : cost v p a b = 0 := by
  rw [cost,p.loss_zero e,p.loss_zero e,zero_add]

include A

theorem pair_cost (e : f.Regular a b) (w : f.Regular c d) :
    cost v p a b + cost v p (-a) (-b) = cost v p c d + cost v p (-c) (-d) := by
  unfold cost
  linarith only [A.sum e w,A.sum (f.regular_neg e) (f.regular_neg w),f.neg_r_pair r e w]

theorem pair_pos (hn : ¬f.NegConst r) (e : f.Regular a b) :
    0 < cost v p a b + cost v p (-a) (-b) := by
  by_contra! q
  apply hn
  intro i j k t ei ek
  have u : cost v p i j = 0 := by
    linarith only [q,A.pair_cost e ei,A.cost_nonneg i j,A.cost_nonneg (-i) (-j)]
  have w : cost v p k t = 0 := by
    linarith only [q,A.pair_cost e ek,A.cost_nonneg k t,A.cost_nonneg (-k) (-t)]
  unfold cost at u w
  linarith only [A.sum ei ek,u,w]

theorem drop (hn : ¬f.NegConst r) (e : f.Regular a b) :
    U (-(v.low a b)) = 0 ∨ U (-(v.low (-a) (-b))) = 0 := by
  by_contra! q
  have u := dry (p := p) (lt_of_le_of_ne (A.pos a b) q.1.symm)
  have w := dry (p := p) (lt_of_le_of_ne (A.pos (-a) (-b)) q.2.symm)
  linarith only [A.pair_pos hn e,u,w]

theorem val (hn : ¬f.NegConst r) (e : f.Regular a b) :
    U (-(v.low a b)) = rel (A.form (v.tan a b)) := by
  rw [A.form_apply e]
  rcases A.drop hn e with q|q
  · rw [q,zero_sub,rel_of_nonpos (neg_nonpos.mpr (A.pos _ _))]
  rw [q,sub_zero,rel_of_nonneg (A.pos _ _)]

theorem zero (hn : ¬f.NegConst r) : U v.C.Z = 0 := by
  obtain ⟨x,y,_,e⟩ := f.dense f.small_zero (U := Set.univ) univ_mem
  have q : U (-(v.low 0 0)) = 0 := by
    rcases A.drop hn e with k|k
    · exact A.germ.rev_center e.1 k
    exact A.germ.rev_center (f.small_neg e.1) k
  rwa [v.low_zero,neg_neg] at q

theorem fixed_on (hn : ¬f.NegConst r) (e : f.Regular a b) (w : f.Regular c d)
    (i : 0 < U (-(v.low (-a) (-b)))) (j : 0 < U (-(v.low (-c) (-d)))) :
    f.F.parX r (v.low a b) v.y = f.F.parX r (v.low c d) v.y ∧
      p.d (v.low a b) v.y = p.d (v.low c d) v.y := by
  have eq := A.pair_cost e w
  have pe := A.pair_pos hn e
  rw [dry i,dry j,add_zero,add_zero] at eq
  rw [dry i,add_zero] at pe
  have down := A.pair e w
  rw [p.loss_zero i,p.loss_zero j,add_zero,add_zero] at down
  unfold cost at eq pe
  have up : p.loss (-(v.low a b)) v.y = p.loss (-(v.low c d)) v.y := by linarith only [eq,down]
  have he := p.d_of_loss (A.pos _ _) (A.pos _ _) up down (by
    by_contra! k
    linarith only [pe,k.1,k.2])
  exact ⟨by linarith only [eq,A.sum e w],
    by linarith only [he,p.d_pair (A.gen e.2.1) v.y,p.d_pair (A.gen w.2.1) v.y]⟩

theorem same (hn : ¬f.NegConst r) (e : f.Regular a b) (w : f.Regular c d)
    (h : 0 < A.form (v.tan a b)*A.form (v.tan c d)) :
    f.F.parX r (v.low a b) v.y = f.F.parX r (v.low c d) v.y ∧
      p.d (v.low a b) v.y = p.d (v.low c d) v.y := by
  rw [A.form_apply e,A.form_apply w] at h
  rcases (mul_pos_iff.mp h) with ⟨x,y⟩|⟨x,y⟩
  · have i : 0 < U (-(v.low (- -a) (- -b))) := by
      rw [neg_neg,neg_neg]
      linarith only [x,A.pos (-a) (-b)]
    have j : 0 < U (-(v.low (- -c) (- -d))) := by
      rw [neg_neg,neg_neg]
      linarith only [y,A.pos (-c) (-d)]
    obtain ⟨q,s⟩ := A.fixed_on hn (f.regular_neg e) (f.regular_neg w) i j
    exact ⟨by linarith only [q,f.neg_r_pair r e w],
      by linarith only [s,A.germ.sum e.1 (A.gen e.2.1) (A.gen e.2.2),
        A.germ.sum w.1 (A.gen w.2.1) (A.gen w.2.2)]⟩
  exact A.fixed_on hn e w (by linarith only [x,A.pos a b]) (by linarith only [y,A.pos c d])

theorem flat (hn : ¬f.NegConst r) (h : ∀ a b, A.form (v.tan a b) = 0) : V v.C.Z = 0 := by
  by_contra k
  apply hn
  intro i j g t e w
  have u := A.val hn e
  have q := A.val hn w
  rw [h,rel_of_nonpos le_rfl] at u q
  obtain ⟨b₁,b₂⟩ := A.fixed e w (A.other e k) u (A.other w k) q
  linarith only [b₁,b₂,A.sum e w]

theorem conclude (hn : ¬f.NegConst r) : ∃ L : Form X, f.NegCarrier r L p V :=
  ⟨A.form,A.zero hn,fun e => A.val hn e,fun e w => A.same hn e w,A.flat hn⟩

end NegLaw

theorem NegCarrier.valSmall {L : Form X} (q : f.NegCarrier r L p V)
    (e : f.Small a b) (hU : Shallow U) : U (-(v.low a b)) = rel (L (v.tan a b)) := by
  have left : Continuous (fun z : ℝ × ℝ => U (-(v.low z.1 z.2))) := hU.cont.comp v.low_cont.neg
  have right : Continuous (fun z : ℝ × ℝ => rel (L (v.tan z.1 z.2))) :=
    continuous_const.max (L.continuous_of_finiteDimensional.comp v.tan_cont)
  by_contra k
  have ht : ∀ᶠ z : ℝ × ℝ in 𝓝 (a,b), U (-(v.low z.1 z.2)) ≠ rel (L (v.tan z.1 z.2)) :=
    (isOpen_ne_fun left right).eventually_mem k
  obtain ⟨x,y,i,hx⟩ := f.dense e ht
  exact i (q.val hx)

end MaxFive.Twin.Vert.Frame
end
end

/- VertNegCarrier -/
section
noncomputable section
namespace MaxFive.Twin.Vert.Frame

variable {m : Twin} {v : m.Vert} (f : v.Frame) {l r : ℝ}

def neg_T_law (h : m.ParEdge l r) (hk : v.k = -1) (hs : m.v.s = 1) :
    f.NegLaw r f.F.t m.N where
  sh := m.shT
  germ := f.t
  gen e := e.t
  pos a b := (h.nonneg (m.W.neg_mem (v.low_mem a b))).1
  other e hn := by
    apply lt_of_le_of_ne (h.nonneg e.2.1.neg.mem).2
    intro q
    apply hn
    simpa only [v.low_zero,neg_neg] using f.n_rev_center e.1 q.symm
  sum e w := f.neg_T_sum h hk hs e w
  pair e w := by
    rw [(f.neg_T_cost h hk hs e).2,(f.neg_T_cost h hk hs (f.regular_neg e)).2,
      (f.neg_T_cost h hk hs w).2,(f.neg_T_cost h hk hs (f.regular_neg w)).2]
    exact f.neg_ap_pair e w
  fixed e w n t n' t' :=
    f.F.fixed_p h.toParBase (f.neg_edge_high h (by rw [hk];norm_num) e)
      (f.neg_edge_high h (by rw [hk];norm_num) w) v.y_b
      (by simpa only [mul_zero,sub_zero] using h.lo)
      (by simpa only [mul_zero,sub_zero] using h.hi) n t n' t'

def neg_N_law (h : m.ParEdge l r) (hk : v.k = -1) (hs : m.v.s = -1) :
    f.NegLaw r f.F.n m.T where
  sh := m.shN
  germ := f.n
  gen e := e.n
  pos a b := (h.nonneg (m.W.neg_mem (v.low_mem a b))).2
  other e hn := by
    apply lt_of_le_of_ne (h.nonneg e.2.1.neg.mem).1
    intro q
    apply hn
    simpa only [v.low_zero,neg_neg] using f.t_rev_center e.1 q.symm
  sum e w := f.neg_N_sum h hk hs e w
  pair e w := by
    rw [(f.neg_N_cost h hk hs e).2,(f.neg_N_cost h hk hs (f.regular_neg e)).2,
      (f.neg_N_cost h hk hs w).2,(f.neg_N_cost h hk hs (f.regular_neg w)).2]
    linarith only [f.neg_am_pair e w]
  fixed e w t n t' n' :=
    f.F.fixed_q h.toParBase (f.neg_edge_high h (by rw [hk];norm_num) e)
      (f.neg_edge_high h (by rw [hk];norm_num) w) v.y_b
      (by simpa only [mul_zero,sub_zero] using h.lo)
      (by simpa only [mul_zero,sub_zero] using h.hi) t n t' n'

theorem neg_T (h : m.ParEdge l r) (hk : v.k = -1) (_ha : v.C.α = 1) (hs : m.v.s = 1)
    (hn : ¬f.NegConst r) : ∃ L : Form X, f.NegCarrier r L f.F.t m.N :=
  (f.neg_T_law h hk hs).conclude hn

theorem neg_N (h : m.ParEdge l r) (hk : v.k = -1) (_ha : v.C.α = 1) (hs : m.v.s = -1)
    (hn : ¬f.NegConst r) : ∃ L : Form X, f.NegCarrier r L f.F.n m.T :=
  (f.neg_N_law h hk hs).conclude hn

end MaxFive.Twin.Vert.Frame
end
end

/- VertNegCenters -/
section
noncomputable section
namespace MaxFive.Twin.Vert

variable {m : Twin} (v : m.Vert) {l r a b : ℝ}

theorem neg_low_nt (h : m.ParEdge l r) (hk : v.k = -1) (ha : v.C.α = 1)
    (e : max |a| |b| < 1) :
    m.N (v.low a b) - m.T (v.low a b) =
      -a - m.α (v.low a b) + m.e * (max |a| |b| + a) := by
  have p := v.low_ap_neg_one hk ha e
  have z : m.v.g (v.low a b) = 0 := v.edge_pt_zero h e
  rw [Ap,h.sign,mul_one,z,mul_zero,v.low_g_neg_one hk ha e] at p
  linarith only [p]

theorem neg_high_nt (h : m.ParEdge l r) (hk : v.k = -1) (e : max |a| |b| < 1) :
    m.N (-(v.low a b)) - m.T (-(v.low a b)) =
      1 + m.α (v.low a b) + m.e * (max |a| |b| - 1) := by
  have hn : v.k < 0 := by rw [hk];norm_num
  have p := v.low_rev_ap_neg hn e
  have z : m.v.g (-(v.low a b)) = 0 := v.edge_rev_zero h e
  rw [Ap,h.sign,mul_one,z,mul_zero,v.low_rev_g_neg hn e,map_neg] at p
  linarith only [p]

theorem neg_centers (h : m.ParEdge l r) (hk : v.k = -1) (ha : v.C.α = 1) :
    (m.N v.C.Z - m.T v.C.Z) + (m.N (-v.C.Z) - m.T (-v.C.Z)) = 1 - m.e := by
  have e : max |(0:ℝ)| |(0:ℝ)| < 1 := by norm_num
  have p := v.neg_low_nt h hk ha e
  have q := v.neg_high_nt h hk e
  simp only [v.low_zero,neg_neg,abs_zero,max_self] at p q
  linarith only [p,q]

namespace Frame
variable {v} (f : v.Frame)

theorem neg_even (h : m.ParEdge l r) (hk : v.k = -1) (ha : v.C.α = 1) (e : f.Small a b) :
    (m.N (v.low a b) + m.N (v.low (-a) (-b)) - 2*m.N (-v.C.Z)) -
    (m.T (v.low a b) + m.T (v.low (-a) (-b)) - 2*m.T (-v.C.Z)) =
      2*m.e*max |a| |b| := by
  have p := v.neg_low_nt h hk ha (f.small_lt e)
  have q := v.neg_low_nt h hk ha (f.small_lt (f.small_neg e))
  have w := v.neg_low_nt h hk ha (f.small_lt f.small_zero)
  have i : m.α (v.low a b) + m.α (v.low (-a) (-b)) = 2*m.α (v.low 0 0) := by
    rw [v.low_lin_neg,v.low_lin a b,map_add,map_sub]
    ring
  rw [abs_neg,abs_neg] at q
  rw [abs_zero,max_self] at w
  rw [← v.low_zero]
  linarith only [p,q,w,i]

end Frame
end MaxFive.Twin.Vert
end
end

/- ParDupNeg -/
section
noncomputable section
namespace MaxFive.Twin.Vert
variable {m : Twin} {v : m.Vert} {l r : ℝ}

namespace Frame
variable (f : v.Frame) {L : Form X} {a b c d : ℝ}
  (h : m.ParEdge l r) (hk : v.k = -1) (ha : v.C.α = 1) (hs : m.v.s = -1)
  (u : f.NegCarrier r L f.F.n m.T)
include h hk ha

private lemma upper_pair_neg_dup (e : f.Small a b) :
    (m.N (-(v.low a b)) + m.N (-(v.low (-a) (-b))) - 2*m.N v.C.Z) -
    (m.T (-(v.low a b)) + m.T (-(v.low (-a) (-b))) - 2*m.T v.C.Z) =
      2*m.e*max |a| |b| := by
  have n := v.even_pair m.shN a b
  have t := v.even_pair m.shT a b
  rw [v.low_zero,neg_neg] at n t
  linarith only [n,t,f.neg_even h hk ha e]

include u

private lemma negative_center : 0 < m.N (-v.C.Z) := by
  have i := h.nonneg (show v.C.Z ∈ m.W from v.zero)
  have j := h.nonneg (m.W.neg_mem (show v.C.Z ∈ m.W from v.zero))
  apply j.2.lt_of_ne
  intro hz
  have s := v.neg_centers h hk ha
  rw [u.zero,← hz] at s
  obtain ⟨x,y,e,p,q⟩ := f.neg_kernel L
  have n := u.valSmall e m.shN
  have n' := u.valSmall (f.small_neg e) m.shN
  rw [q,rel_of_nonpos le_rfl] at n
  rw [← v.tan_neg,map_neg,q,neg_zero,rel_of_nonpos le_rfl] at n'
  have a₀ := f.upper_pair_neg_dup h hk ha e
  rw [n,n',u.zero] at a₀
  have k := (h.nonneg (m.W.neg_mem (v.low_mem x y))).1
  have k' := (h.nonneg (m.W.neg_mem (v.low_mem (-x) (-y)))).1
  rcases m.he with a|a
  · linarith only [s,i.1,j.1,a]
  rw [a] at a₀
  linarith only [s,j.1,a,a₀,p,k,k']

private lemma positive_zeros (z : ∀ x y, L (v.tan x y) = 0) :
    m.e = 0 ∧ m.T v.C.Z = 0 ∧
      ∀ {a b}, f.Regular a b → m.N (-(v.low a b)) = 0 ∧ m.T (-(v.low a b)) = 0 := by
  have n {a b} (e : f.Regular a b) : m.N (-(v.low a b)) = 0 := by
    rw [u.val e,z,rel_of_nonpos le_rfl]
  have t := u.flat z
  have s {a b} (e : f.Regular a b) : m.T (-(v.low a b)) + m.T (-(v.low (-a) (-b))) =
      -(2*m.e*max |a| |b|) := by
    have g := f.upper_pair_neg_dup h hk ha e.1
    rw [n e,n (f.regular_neg e),u.zero,t] at g
    linarith only [g]
  have he : m.e = 0 := by
    obtain ⟨x,y,e,p⟩ := f.sample_P
    rcases m.he with w|w
    · exact w
    have q := s e
    rw [w] at q
    linarith only [q,(h.nonneg e.2.1.neg.mem).1,(h.nonneg e.2.2.neg.mem).1,
      le_abs_self x,le_max_left |x| |y|,p,abs_nonneg y]
  refine ⟨he,t,?_⟩
  intro x y e
  have q := s e
  rw [he] at q
  exact ⟨n e,by linarith only [q,(h.nonneg e.2.1.neg.mem).1,(h.nonneg e.2.2.neg.mem).1]⟩

include hs

private lemma zero_form (hn : 0 < m.N (-v.C.Z)) : ∀ x y, L (v.tan x y) = 0 := by
  by_contra hL
  obtain ⟨a,b,e,w,g⟩ := f.neg_sample_Q L hL
  obtain ⟨x,y,k,p⟩ := f.sample_P
  have i := f.regular_neg k
  have q := f.neg_closed_r h hk ha hs i (by simpa only [neg_neg,abs_neg] using p)
  rw [f.neg_zero_c h hk ha hs hn] at q
  have t : 0 < m.N (-(v.low a b)) := by rw [u.val e,rel_of_nonneg g.le];exact g
  have r₀ := f.neg_N_sum h hk hs e i
  rw [f.F.n.loss_zero t,f.F.n.loss_zero t] at r₀
  linarith only [r₀,q,f.neg_tau_pos h hk ha,f.neg_Q_nonpos h hk ha hs hn e w,
    f.F.par_q_nonneg h.toParBase i.2.1.neg v.y,f.F.par_q_nonneg h.toParBase i.2.1.neg (-v.y)]

private lemma contradict_down (e : f.Regular a b) (p : |b| < -a)
    (k : f.Regular c d) (q : |c| < |d|) : False := by
  have hn := f.negative_center h hk ha u
  have z := f.zero_form h hk ha hs u hn
  obtain ⟨he,t,g⟩ := f.positive_zeros h hk ha u z
  have x := f.neg_closed_r h hk ha hs e p
  rw [f.neg_zero_c h hk ha hs hn] at x
  have ne : f.F.parX r (v.low a b) v.y ≠ f.F.parX r (v.low c d) v.y := by
    linarith only [x,f.neg_Q_nonpos h hk ha hs hn k q,f.neg_tau_pos h hk ha]
  have i := f.neg_t_descend h hk hs he (f.neg_lambda_nonpos h hk ha hs hn) e k
    (g e).1 (g k).1 (g e).2 (g k).2 ne
  have w := f.neg_closed_p h hk ha hs hn e p
  have b₀ := (f.F.edge_fall_on h (f.neg_edge_low h hk ha k
    ((neg_le_abs c).trans_lt q)) v.y_b).2.1
  have t₀ := (f.F.t.loss_pos (h.nonneg e.2.1.mem).1 (h.lo.trans_eq w.symm)).1
  have t₁ : m.T (v.low c d) = 0 := by
    have s := v.even_pair m.shT c d
    rw [f.t_center e.1 t₀,(g k).2,(g (f.regular_neg k)).2,v.low_zero,neg_neg,t] at s
    linarith only [s,(h.nonneg k.2.1.mem).1,(h.nonneg k.2.2.mem).1]
  rw [f.F.t.loss_at t₀,i] at w
  rw [f.F.t.loss_at t₁] at b₀
  linarith only [w,b₀,h.lo]

omit u in
include f in
lemma neg_edge_impossible : False := by
  obtain ⟨L,k⟩ := f.neg_N h hk ha hs (f.neg_not_const h hk ha hs)
  obtain ⟨x,y,e,p⟩ := f.sample_P
  obtain ⟨c,d,g,q⟩ := f.sample_Q
  exact f.contradict_down h hk ha hs k (f.regular_neg e)
    (by simpa only [neg_neg,abs_neg] using p) g q

end Frame

theorem edge_neg_impossible (v : m.Vert) (h : m.ParEdge l r)
    (hk : v.k = -1) (ha : v.C.α = 1) (hs : m.v.s = -1) : False := by
  obtain ⟨F,g⟩ := v.dense_field
  obtain ⟨f⟩ := v.frame_of_dense F g
  exact f.neg_edge_impossible h hk ha hs

end MaxFive.Twin.Vert
end
end

/- BorderOppPosBase -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.Vert.Frame

variable {m : Twin} {v : m.Vert} {f : v.Frame} {l r a b c d : ℝ}

structure NegRise (f : v.Frame) (l r : ℝ) : Prop where
  h : m.ParEdge l r
  hk : v.k = -1
  ha : v.C.α = 1
  hs : m.v.s = 1

abbrev upX (f : v.Frame) (r a b : ℝ) := f.F.parX r (v.low a b) v.y
abbrev upP (f : v.Frame) (a b : ℝ) := f.F.t.loss (v.low a b) v.y
abbrev upQ (f : v.Frame) (a b : ℝ) := f.F.n.loss (v.low a b) v.y

namespace NegRise

variable (g : f.NegRise l r)
include g

lemma low (a b : ℝ) : 0 ≤ m.T (v.low a b) ∧ 0 ≤ m.N (v.low a b) :=
  g.h.nonneg (v.low_mem a b)

lemma nn (a b : ℝ) : 0 ≤ f.upP a b ∧ 0 ≤ f.upQ a b :=
  ⟨f.F.t.loss_nonneg (g.low a b).1 _, f.F.n.loss_nonneg (g.low a b).2 _⟩

lemma inputs (a b : ℝ) :
    f.F.v.d (v.low a b) v.y = f.upX r a b ∧
      f.F.v.d (v.low a b) v.y - m.v.delta v.y = f.upX r a b - r := by
  rw [f.F.par_vd g.h.toParBase v.y_b,g.hs,g.h.delta_v,g.hs,v.y_b,upX,Field.parX]
  constructor <;> ring

lemma base (e : f.Regular a b) :
    f.F.ap (v.low a b) v.y - f.F.am (v.low a b) v.y = -m.u.delta v.y := by
  rw [f.F.par_ap_sub e.2.1,g.h.D,g.h.delta_u]

lemma active (e : f.Regular a b) (s : |b| < a ∨ |a| < |b|) :
    f.upP a b = rel (f.upX r a b) + f.edgeC ∧
    f.upQ a b = -f.edgeC - rel (f.upX r a b - r) := by
  have l : -a < |b| ∧ |a| ≠ |b| := by
    rcases s with s|s
    · exact ⟨by linarith only [s,abs_nonneg b],(s.trans_le (le_abs_self a)).ne'⟩
    exact ⟨(neg_le_abs a).trans_lt s,s.ne⟩
  have k := f.neg_edge_low g.h g.hk g.ha e l.1
  have u := f.F.bit_plus g.h.toParBase k v.y
  have w := f.F.bit_minus g.h.toParBase k v.y
  have j := (f.neg_open_diff g.h g.hk g.ha e l.1 l.2).1
  rw [edgeDiff,Field.edgeA] at j
  rw [one_mul,g.hs,one_mul,(g.inputs a b).1] at u
  rw [one_mul,g.hs,one_mul,(g.inputs a b).2] at w
  constructor
  · unfold upP
    linarith only [j,u]
  unfold upQ
  linarith only [j,w,g.base e]

lemma shut (e : f.Regular a b) (s : |b| < -a) :
    rel (f.upX r a b) + f.edgeC < f.upP a b ∧
    f.upQ a b < -f.edgeC - rel (f.upX r a b - r) := by
  have p := v.low_g_closed g.hk g.ha (f.reg_lt e) s.le
  have q := v.edge_pt_zero g.h (f.reg_lt e)
  have u := f.F.par_plus g.h.toParBase e.2.1 q v.y
  have w := f.F.par_minus g.h.toParBase e.2.1 q v.y
  have j := (f.neg_closed_diff g.h g.hk g.ha e s).1
  have t := f.neg_tau_pos g.h g.hk g.ha
  rw [edgeDiff,Field.edgeA] at j
  rw [p,relJet_zero,g.hs,one_mul,(g.inputs a b).1] at u
  rw [p,relJet_zero,g.hs,one_mul,(g.inputs a b).2] at w
  constructor
  · unfold upP
    linarith only [j,u,t,le_rel (f.F.u.d (v.low a b) v.y)]
  unfold upQ
  linarith only [j,w,t,g.base e,le_rel (f.F.u.d (v.low a b) v.y - m.u.delta v.y)]

lemma offset_pos : 0 < -f.edgeC := by
  obtain ⟨a,b,e,p⟩ := f.sample_P
  have q := (g.shut (f.regular_neg e) (by simpa only [abs_neg,neg_neg] using p)).2
  linarith only [q,(g.nn (-a) (-b)).2,rel_nonneg (f.upX r (-a) (-b) - r)]

lemma lower (e : f.Regular a b) (s : |b| < a ∨ |a| < |b|) :
    -f.edgeC ≤ f.upX r a b := by
  have p := (g.active e s).1
  have j := (g.nn a b).1
  rcases le_total (f.upX r a b) 0 with h|h
  · rw [rel_of_nonpos h] at p
    linarith only [p,j,g.offset_pos]
  rw [rel_of_nonneg h] at p
  linarith only [p,j]

lemma normal (e : f.Regular a b) (s : |b| < a ∨ |a| < |b|) :
    f.upP a b = f.upX r a b + f.edgeC := by
  rw [(g.active e s).1,rel_of_nonneg (g.offset_pos.le.trans (g.lower e s))]

lemma cap (e : f.Regular a b) (s : |b| < a ∨ |a| < |b|) :
    f.upX r a b ≤ -f.edgeC + r := by
  linarith only [(g.active e s).2,(g.nn a b).2,le_rel (f.upX r a b - r)]

lemma cap_shut (e : f.Regular a b) (s : |b| < -a) :
    f.upX r a b < -f.edgeC + r := by
  linarith only [(g.shut e s).2,(g.nn a b).2,le_rel (f.upX r a b - r)]

lemma hit (e : f.Regular a b) (s : |b| < a ∨ |a| < |b|)
    (n : 0 < m.N (v.low a b)) :
    f.upX r a b = -f.edgeC + r ∧ f.upP a b = r := by
  have q := (g.active e s).2
  rw [upQ,f.F.n.loss_zero n] at q
  have i : 0 ≤ f.upX r a b - r := by
    by_contra! k
    rw [rel_of_nonpos k.le] at q
    linarith only [q,g.offset_pos]
  rw [rel_of_nonneg i] at q
  constructor <;> linarith only [q,g.normal e s]

end NegRise

end MaxFive.Twin.Vert.Frame
end
end

/- BorderOppPosGain -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.Vert.Frame

variable {m : Twin} {v : m.Vert} {f : v.Frame} {l r a b c d : ℝ}

namespace NegRise
variable (g : f.NegRise l r)
include g

lemma gain (e : f.Regular a b) (p : |b| < a) (k : f.Regular c d) (q : |c| < |d|) :
    f.upP c d + f.upP (-c) (-d) < f.upP a b + f.upP (-a) (-b) := by
  have h := (g.shut (f.regular_neg e) (by simpa only [abs_neg,neg_neg] using p)).1
  have x := g.normal e (.inl p)
  have y := g.normal k (.inr q)
  have z := g.normal (f.regular_neg k) (.inr (by simpa only [abs_neg] using q))
  have w : f.upX r a b + f.upX r (-a) (-b) = f.upX r c d + f.upX r (-c) (-d) :=
    f.neg_r_pair r e k
  linarith only [h,x,y,z,w,le_rel (f.upX r (-a) (-b))]

lemma t_origin : m.T (v.low 0 0) = 0 := by
  obtain ⟨a,b,e,p⟩ := f.sample_P
  obtain ⟨c,d,k,q⟩ := f.sample_Q
  have h := g.gain e p k q
  have s : 0 < f.upP a b ∨ 0 < f.upP (-a) (-b) := by
    by_contra! n
    linarith only [h,n.1,n.2,(g.nn c d).1,(g.nn (-c) (-d)).1]
  rcases s with s|s
  · exact f.t_center e.1 (f.F.t.loss_pos (g.low a b).1 s).1
  exact f.t_center (f.small_neg e.1) (f.F.t.loss_pos (g.low (-a) (-b)).1 s).1

lemma variation : ¬ f.NegConst r := by
  intro fixed
  obtain ⟨a,b,e,p⟩ := f.sample_P
  let u := -f.edgeC - rel (f.upX r (-a) (-b) - r)
  have h : f.upQ (-a) (-b) < u :=
    (g.shut (f.regular_neg e) (by simpa only [abs_neg,neg_neg] using p)).2
  have hu := (g.nn (-a) (-b)).2.trans_lt h
  have w {i j : ℝ} (k : f.Regular i j) (q : |j| < i ∨ |i| < |j|) : f.upQ i j = u := by
    have t : f.upX r i j = f.upX r (-a) (-b) := fixed k (f.regular_neg e)
    rw [(g.active k q).2,t]
  have eq := f.neg_push f.F.n f.n (fun k => k.n) (fun i j => (g.low i j).2) hu w e p
  exact h.ne eq

end NegRise

end MaxFive.Twin.Vert.Frame
end
end

/- BorderOppPosHalf -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.Vert.Frame

variable {m : Twin} {v : m.Vert} {f : v.Frame} {l r a b c d : ℝ}

namespace NegRise
variable (g : f.NegRise l r) {L J : Form X}
include g

lemma t_even (x : f.NegCarrier r L f.F.t m.N) (e : f.Regular a b) :
    m.T (v.low a b) + m.T (v.low (-a) (-b)) = |L (v.tan a b)| := by
  have i := v.even_pair m.shT a b
  have j : m.T (-(v.low 0 0)) = 0 := by rw [v.low_zero,neg_neg,x.zero]
  rw [g.t_origin,j,x.val e,x.val (f.regular_neg e),← v.tan_neg,map_neg,
    rel_abs,rel_abs,abs_neg] at i
  linarith only [i]

lemma t_half (x : f.NegCarrier r L f.F.t m.N) (dir : J = L ∨ J = -L)
    (e : f.Regular a b) (p : |b| < -a) (u : 0 < J (v.tan a b)) : False := by
  have z : ¬∀ i j, J (v.tan i j) = 0 := fun h => u.ne' (h a b)
  obtain ⟨c,d,k,q,w⟩ := f.neg_sample_Q J z
  have amp {i j : ℝ} (s : f.Regular i j) (t : 0 < J (v.tan i j)) :
      m.T (v.low i j) + m.T (v.low (-i) (-j)) = J (v.tan i j) := by
    rw [g.t_even x s,← abs_of_pos t]
    rcases dir with rfl|rfl
    · rfl
    rw [LinearMap.neg_apply,abs_neg]
  have sync {i j : ℝ} (s : f.Regular i j) (t : 0 < J (v.tan i j)) :
      f.upX r i j = f.upX r c d ∧ f.F.t.d (v.low i j) v.y = f.F.t.d (v.low c d) v.y := by
    apply x.same s k
    have h := mul_pos t w
    rcases dir with rfl|rfl
    · exact h
    simpa only [LinearMap.neg_apply,neg_mul_neg] using h
  have more {i j : ℝ} (s : f.Regular i j) (p' : |j| < -i) (t : 0 < J (v.tan i j)) :
      f.upP c d < f.upP i j := by
    rw [(g.active k (.inr q)).1,← (sync s t).1]
    exact (g.shut s p').1
  have vanish {i j : ℝ} (s : f.Regular i j) (p' : |j| < -i) (t : 0 < J (v.tan i j)) :
      m.T (v.low i j) = 0 :=
    (f.F.t.loss_pos (g.low i j).1 ((g.nn c d).1.trans_lt (more s p' t))).1
  have lin : ∀ i j, (f.lt + J) (v.tan i j) = 0 := by
    apply sample_vanish e (f.lt + J)
    have s : ∀ᶠ z : ℝ × ℝ in 𝓝 (a,b), |z.2| < -z.1 :=
      continuous_snd.abs.continuousAt.eventually_lt continuous_fst.neg.continuousAt p
    have t : ∀ᶠ z : ℝ × ℝ in 𝓝 (a,b), 0 < J (v.tan z.1 z.2) :=
      (lin_near (v := v) J).continuousAt.eventually_const_lt u
    filter_upwards [s,t] with z hz ht
    intro r
    rw [LinearMap.add_apply]
    linarith only [f.t_diff r.1,amp r ht,vanish r hz ht]
  have h := lin c d
  rw [LinearMap.add_apply] at h
  have y : m.T (v.low c d) = 0 := by linarith only [h,amp k w,f.t_diff k.1]
  apply (more e p u).ne
  rw [upP,upP,f.F.t.loss_at y,f.F.t.loss_at (vanish e p u),(sync e u).2]

lemma flat (x : f.NegCarrier r L f.F.t m.N) : ∀ i j, L (v.tan i j) = 0 := by
  by_contra h
  obtain ⟨a,b,e,p,t⟩ := f.neg_sample_closed L h
  rcases t.lt_or_gt with k|k
  · exact g.t_half x (J := -L) (.inr rfl) e p (by rw [LinearMap.neg_apply]; exact neg_pos.mpr k)
  exact g.t_half x (J := L) (.inl rfl) e p k

lemma t_zero (x : f.NegCarrier r L f.F.t m.N) (e : f.Regular a b) :
    m.T (v.low a b) = 0 := by
  have i := g.t_even x e
  rw [g.flat x a b,abs_zero] at i
  linarith only [i,(g.low a b).1,(g.low (-a) (-b)).1]

lemma n_pair (x : f.NegCarrier r L f.F.t m.N) (z : m.N (v.low 0 0) = 0)
    (e : f.Regular a b) :
    m.N (v.low a b) + m.N (v.low (-a) (-b)) = 2*max |a| |b| := by
  have t := g.t_origin
  rw [v.low_zero] at z t
  have w : m.e = 1 := by
    linarith only [v.neg_centers g.h g.hk g.ha,x.zero,x.flat (g.flat x),t,z]
  have i := f.neg_even g.h g.hk g.ha e.1
  rw [w,z,t,g.t_zero x e,g.t_zero x (f.regular_neg e)] at i
  linarith only [i]

lemma zero_Q : ∃ c d, f.Regular c d ∧ |c| < |d| ∧ m.N (v.low c d) = 0 := by
  obtain ⟨a,b,e,p⟩ := f.sample_P
  obtain ⟨c,d,k,q⟩ := f.sample_Q
  have q' : |-c| < |-d| := by simpa only [abs_neg] using q
  rcases (g.low c d).2.eq_or_lt with u|u
  · exact ⟨c,d,k,q,u.symm⟩
  rcases (g.low (-c) (-d)).2.eq_or_lt with w|w
  · exact ⟨-c,-d,f.regular_neg k,q',w.symm⟩
  have i := (g.hit k (.inr q) u).1
  have j := (g.hit (f.regular_neg k) (.inr q') w).1
  have s := g.cap_shut (f.regular_neg e) (by simpa only [abs_neg,neg_neg] using p)
  have t : f.upX r a b + f.upX r (-a) (-b) = f.upX r c d + f.upX r (-c) (-d) :=
    f.neg_r_pair r e k
  exfalso
  linarith only [i,j,s,t,g.cap e (.inl p)]

lemma pos_P (x : f.NegCarrier r L f.F.t m.N) (k : f.Regular c d)
    (q : |c| < |d|) (n : m.N (v.low c d) = 0) :
    ∃ a b, f.Regular a b ∧ |b| < a ∧ 0 < m.N (v.low a b) := by
  by_contra! h
  have t := f.n_center k.1 n
  obtain ⟨a,b,e,p⟩ := f.sample_P
  let A : Form X := f.ln + (2:ℝ) • (LinearMap.proj (v.C.π 0) : Form X)
  have az (i j : ℝ) : A (v.tan i j) = f.ln (v.tan i j) + 2*i := by
    unfold A
    rw [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,LinearMap.proj_apply,tan,v.pt0]
  have w : ∀ i j, A (v.tan i j) = 0 := by
    apply sample_vanish e A
    have s : ∀ᶠ z : ℝ × ℝ in 𝓝 (a,b), |z.2| < z.1 :=
      continuous_snd.abs.continuousAt.eventually_lt continuous_fst.continuousAt p
    filter_upwards [s] with z hz
    intro u
    have i := g.n_pair x t u
    rw [max_eq_left (hz.le.trans (le_abs_self _)),
      abs_of_pos ((abs_nonneg z.2).trans_lt hz)] at i
    rw [az]
    linarith only [i,f.n_diff u.1,h z.1 z.2 u hz,(g.low z.1 z.2).2]
  have j := w c d
  have i := g.n_pair x t k
  rw [max_eq_right q.le] at i
  rw [az] at j
  linarith only [j,i,n,f.n_diff k.1,q,le_abs_self c]

lemma clash (x : f.NegCarrier r L f.F.t m.N) (e : f.Regular a b)
    (k : f.Regular c d) (p : |b| < a) (q : |c| < |d|)
    (h : 0 < m.N (v.low a b)) (w : 0 < m.N (v.low c d)) : False := by
  have i := (g.hit e (.inl p) h).2
  have j := (g.hit k (.inr q) w).2
  have u : f.upP a b = -f.F.t.d (v.low a b) v.y :=
    (f.F.t.loss_pos (g.low a b).1 (g.h.pos.trans_eq i.symm)).2
  have u' : f.upP c d = -f.F.t.d (v.low c d) v.y :=
    (f.F.t.loss_pos (g.low c d).1 (g.h.pos.trans_eq j.symm)).2
  have s : f.F.t.d (v.low (-a) (-b)) v.y = f.F.t.d (v.low (-c) (-d)) v.y := by
    linarith only [i,j,u,u',f.t_sum e,f.t_sum k]
  have v' : f.upP (-a) (-b) = f.upP (-c) (-d) := by
    rw [upP,upP,f.F.t.loss_at (g.t_zero x (f.regular_neg e)),
      f.F.t.loss_at (g.t_zero x (f.regular_neg k)),s]
  linarith only [g.gain e p k q,i,j,v']

lemma impossible (x : f.NegCarrier r L f.F.t m.N) : False := by
  obtain ⟨c,d,k,q,n⟩ := g.zero_Q
  obtain ⟨a,b,e,p,h⟩ := g.pos_P x k q n
  have i := g.n_pair x (f.n_center k.1 n) k
  rw [n,max_eq_right q.le] at i
  have w : 0 < m.N (v.low (-c) (-d)) := by linarith only [i,q,abs_nonneg c]
  exact g.clash x e (f.regular_neg k) p (by simpa only [abs_neg] using q) h w

end NegRise

end MaxFive.Twin.Vert.Frame
end
end

/- BorderOppPos -/
section
noncomputable section
namespace MaxFive.Twin.Vert

theorem edge_neg_pos {m : Twin} (v : m.Vert) {l r : ℝ} (h : m.ParEdge l r)
    (hk : v.k = -1) (ha : v.C.α = 1) (hs : m.v.s = 1) : False := by
  obtain ⟨F,j⟩ := v.dense_field
  obtain ⟨f⟩ := v.frame_of_dense F j
  have g : f.NegRise l r := ⟨h,hk,ha,hs⟩
  obtain ⟨L,x⟩ := f.neg_T h hk ha hs g.variation
  exact g.impossible x

end MaxFive.Twin.Vert
end
end

/- Border -/
section
noncomputable section
namespace MaxFive.Twin

variable {m : Twin} {l r a : ℝ}

theorem Vert.edge_impossible (v : m.Vert) (h : m.ParEdge l r) : False := by
  obtain ⟨hk,ha⟩ := v.edge_dup h
  rcases hk with hk|hk
  · obtain ⟨f⟩ := v.frame
    rcases lt_or_gt_of_ne v.d_ne with hd|hd
    · apply f.final_edge_plus h hk
      exact fun {_i _j _u _w} hp hq p q => f.edge_pos_inc h hk ha hd hp hq p q
    have kp : 0 < v.k := by rw [hk]; exact zero_lt_one
    apply f.final_edge h hk
    exact fun {_i _j _u _w} hp hq p q => f.inc_edge h kp hd hp hq p q
  rcases m.v.sign with s|s
  · exact v.edge_neg_pos h hk ha s
  exact v.edge_neg_impossible h hk ha s

theorem Border.impossible (h : m.Border a) : False := by
  obtain ⟨_,_,e,⟨v⟩⟩ := h.to_vert
  exact v.edge_impossible e

end MaxFive.Twin
end
end

/- NetworkCommon -/
section
noncomputable section
namespace MaxFive
namespace Reduction
open Finset

def orient (c : ℝ) : ℝ := if c < 0 then -1 else 1

lemma orient_sign (c : ℝ) : orient c = 1 ∨ orient c = -1 := by
  unfold orient
  split
  · right; rfl
  · left; rfl

lemma scalar (a x : ℝ) : orient a * rel (|a| * x) = a * rel x := by
  have scal : rel (|a| * x) = |a| * rel x := by
    rcases le_total x 0 with h|h
    · rw [rel_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) h), rel_of_nonpos h,
        mul_zero]
    rw [rel_of_nonneg (mul_nonneg (abs_nonneg _) h), rel_of_nonneg h]
  rw [scal, ← mul_assoc]
  rcases lt_or_ge a 0 with e|e
  · rw [orient, ite_eq_left e, abs_of_neg e]
    ring
  rw [orient, ite_eq_right (not_lt.mpr e), abs_of_nonneg e, one_mul]

def normalize (c : ℝ) (f : X → ℝ) (hf : Shallow f) (hi : Invariant f) : Gate where
  s := orient c
  sign := orient_sign _
  g x := |c| * f x
  sh := hf.mul _
  shift x t := congrArg (fun r => |c| * r) (hi x t)

lemma normalized (c : ℝ) (f : X → ℝ) (hf : Shallow f) (hi : Invariant f) (x : X) :
    (normalize c f hf hi).val x = c * rel (f x) := scalar c (f x)

lemma pair_of_shift (c : ℝ) (f g : X → ℝ) (hf : Shallow f) (hi : Invariant f)
    (hg : Shallow g) (hj : Invariant g)
    (h : ∃ d : Form X, ∀ x, f x - g x = d x) :
    ∃ a : PairGate, (∀ x, a.val x = c * rel (f x)) ∧
                     ∀ x, a.minus.val x = c * rel (g x) := by
  obtain ⟨d,hd⟩ := h
  have kill : d unit5 = 0 := by
    have H := hd (0 + (1:ℝ) • unit5)
    rw [hi, hj, hf.at_zero, hg.at_zero, zero_add, one_smul] at H
    exact H.symm.trans (sub_self _)
  refine ⟨⟨normalize c f hf hi, |c| • d, by simp [kill]⟩, normalized c f hf hi, ?_⟩
  intro x
  change orient c * rel (|c| * f x - (|c| • d) x) = c * rel (g x)
  rw [LinearMap.smul_apply, smul_eq_mul, ← hd, ← mul_sub, sub_sub_cancel, scalar]

lemma other_two {i k : Fin 4} (ne : i ≠ k) :
    ∃ a b : Fin 4, a ≠ b ∧ (univ \ {i,k} : Finset (Fin 4)) = {a,b} ∧
      a ≠ i ∧ a ≠ k ∧ b ≠ i ∧ b ≠ k := by
  have c : (univ \ {i,k} : Finset (Fin 4)).card = 2 := by
    rw [card_sdiff_of_subset (subset_univ _)]
    simp [ne]
  obtain ⟨a,b,h,e⟩ := card_eq_two.mp c
  have ha : a ∈ (univ \ {i,k} : Finset (Fin 4)) := by rw [e]; simp
  have hb : b ∈ (univ \ {i,k} : Finset (Fin 4)) := by rw [e]; simp
  simp only [mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and, not_or] at ha hb
  exact ⟨a,b,h,e,ha.1,ha.2,hb.1,hb.2⟩

lemma one_product {a v : Fin 4 → ℝ} {i : Fin 4} {c : ℝ}
    (hi : 0 < a i) (e : ∀ j, j ≠ i → a j = 0) (h : (∑ j, v j * rel (a j)) = c) :
    v i * a i = c := by
  rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ ne => by
        simp only [e j ne, rel, max_self, mul_zero]), rel_of_nonneg hi.le] at h
  exact h

lemma heads {a d v : Fin 4 → ℝ}
    (hp : (∑ j, v j * rel (a j)) = 1) (hm : (∑ j, v j * rel (d j)) = -1) :
    (∃ i, 0 < a i ∧ 0 < v i) ∧ (∃ k, 0 < d k ∧ v k < 0) := by
  constructor
  · by_contra! H
    have e : (∑ j, v j * rel (a j)) ≤ 0 := by
      refine sum_nonpos fun j _ => ?_
      rcases le_or_gt (a j) 0 with h|h
      · simp [rel_of_nonpos h]
      exact mul_nonpos_of_nonpos_of_nonneg (H j h) (rel_nonneg _)
    linarith
  by_contra! H
  have e : 0 ≤ ∑ j, v j * rel (d j) := by
    refine sum_nonneg fun j _ => ?_
    rcases le_or_gt (d j) 0 with h|h
    · simp [rel_of_nonpos h]
    exact mul_nonneg (H j h) (rel_nonneg _)
  linarith

end Reduction
end MaxFive
end
end

/- Network -/
section
noncomputable section
namespace MaxFive.Reduction
open Finset
open MaxSaturation (Net AtEnd pos cut)

lemma shallow_cut (a : ℝ) (L : Form X) : Shallow (fun x => cut a (L x)) := by
  by_cases h : 0 < a
  · simpa only [cut, ite_eq_left h] using Shallow.lin L
  by_cases e : a = 0
  · simpa only [cut, ite_eq_right h, ite_eq_left e, pos, rel] using Shallow.hinge L
  simpa only [cut, ite_eq_right h, ite_eq_right e] using (Shallow.zero (E := X))

lemma cut_translate (a x t : ℝ) : cut a (x + t * a) = cut a x + t * pos a := by
  rcases lt_trichotomy a 0 with h|h|h
  · simp [cut, not_lt_of_ge h.le, h.ne, pos, max_eq_left h.le]
  · simp [cut, h, pos]
  simp [cut, h, pos, max_eq_right h.le]

variable {p : ℕ} (A : Net 5 p 4)

lemma shallow_G (z : X) (j : Fin 4) : Shallow (A.G z j) :=
  Shallow.sum univ (fun i x => A.U j i * cut (A.w i z) (A.w i x))
    fun i _ => (shallow_cut (A.w i z) (A.w i)).mul _

lemma shifted_G (z : X) (j : Fin 4) (x : X) (t : ℝ) :
    A.G z j (x + t • z) = A.G z j x + t * A.slope z j := by
  simp only [Net.G, Net.slope, map_add, map_smul, smul_eq_mul, cut_translate, mul_sum,
    ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

lemma along {z : X} (hz : z = unit5 ∨ z = -unit5) (j : Fin 4)
    (h : A.slope z j = 0) : Invariant (A.G z j) := by
  intro x t
  rcases hz with rfl|rfl
  · rw [shifted_G, h, mul_zero, add_zero]
  simpa only [neg_smul, smul_neg, neg_neg, h, mul_zero, add_zero] using
    shifted_G A (-unit5) j x (-t)

lemma difference (j : Fin 4) :
    ∃ d : Form X, ∀ x, A.G unit5 j x - A.G (-unit5) j x = d x := by
  obtain ⟨l,hl⟩ := A.antipodes unit5
  obtain ⟨m,hm⟩ := (shallow_G A (-unit5) j).odd
  exact ⟨l j - m, fun x => by rw [LinearMap.sub_apply, ← hl, ← hm]; ring⟩

lemma nonzero_part (z : X) (j : Fin 4) (h : A.slope z j ≠ 0) :
    Shallow (fun x => A.v j * cut (A.slope z j) (A.G z j x)) := by
  by_cases hp : 0 < A.slope z j
  · simpa only [cut, ite_eq_left hp] using (shallow_G A z j).mul (A.v j)
  simpa only [cut, ite_eq_right hp, ite_eq_right h] using
    (Shallow.zero (E := X)).mul (A.v j)

lemma split_gate {z : X} (hz : z = unit5 ∨ z = -unit5) (j : Fin 4) :
    ∃ (R : X → ℝ) (g : Gate), Shallow R ∧
    ∀ x, A.v j * cut (A.slope z j) (A.G z j x) = R x + g.val x := by
  by_cases h : A.slope z j = 0
  · refine ⟨fun _ => 0, normalize (A.v j) _ (shallow_G A z j) (along A hz j h),
      Shallow.zero, fun x => ?_⟩
    simp [h, cut, normalized, pos, rel]
  refine ⟨_, normalize 0 (fun _ => 0) Shallow.zero (fun _ _ => rfl),
    nonzero_part A z j h, fun x => ?_⟩
  simp [normalize, Gate.val, orient, rel]

theorem single_at {z : X} (hz : z = unit5 ∨ z = -unit5)
    (e : AtEnd A.v (A.slope z) (A.G z)) {i k : Fin 4} (ne : i ≠ k)
    (hi : A.slope z i ≠ 0) (hk : A.slope z k ≠ 0) : Nonempty Single := by
  obtain ⟨a,b,hab,hrest,_⟩ := other_two ne
  obtain ⟨r,g,hr,hg⟩ := split_gate A hz a
  obtain ⟨s,f,hs,hf⟩ := split_gate A hz b
  refine ⟨⟨_, (hr.add hs).add ((nonzero_part A z i hi).add (nonzero_part A z k hk)),
    g, f, fun x => ?_⟩⟩
  change MaxSaturation.peak x = _
  rw [e.eq, ← sum_sdiff (subset_univ ({i,k} : Finset (Fin 4))), sum_pair ne,
    hrest, sum_pair hab, hg x, hf x]
  ring

lemma joint_gate (j : Fin 4) (hj : A.slope unit5 j = 0) (hk : A.slope (-unit5) j = 0) :
    ∃ g : PairGate, (∀ x, g.val x = A.v j * pos (A.G unit5 j x)) ∧
       ∀ x, g.minus.val x = A.v j * pos (A.G (-unit5) j x) :=
  pair_of_shift (A.v j) _ _ (shallow_G A _ _) (along A (.inl rfl) j hj)
    (shallow_G A _ _) (along A (.inr rfl) j hk) (difference A j)

theorem dual_at (h : ∀ x, A.homogeneous x = MaxSaturation.peak x)
    {i k : Fin 4} (ai : 0 < A.slope unit5 i) (vi : 0 < A.v i)
    (dk : 0 < A.slope (-unit5) k) (vk : A.v k < 0)
    (aa : ∀ j, j ≠ i → A.slope unit5 j = 0)
    (dd : ∀ j, j ≠ k → A.slope (-unit5) j = 0) : Nonempty Dual := by
  have ne : i ≠ k := by rintro rfl; exact (not_lt_of_ge vi.le) vk
  have ha : AtEnd A.v (A.slope unit5) (A.G unit5) := A.atEnd h 1
  have hd : AtEnd A.v (A.slope (-unit5)) (A.G (-unit5)) := A.atEnd h (-1)
  have c : A.v i * A.slope unit5 i = 1 :=
    one_product ai aa (v := A.v) (A.diagonal h 1).1
  have e : A.v k * A.slope (-unit5) k = -1 :=
    one_product dk dd (v := A.v) (A.diagonal h (-1)).1
  obtain ⟨di,hi⟩ := difference A i
  obtain ⟨dk',hk⟩ := difference A k
  obtain ⟨a,b,hab,hrest,hai,hak,hbi,hbk⟩ := other_two ne
  obtain ⟨u,pu,mu⟩ := joint_gate A a (aa a hai) (dd a hak)
  obtain ⟨v,pv,mv⟩ := joint_gate A b (aa b hbi) (dd b hbk)
  have ci := along A (Or.inr rfl) i (dd i ne)
  have ck := along A (Or.inl rfl) k (aa k ne.symm)
  refine ⟨⟨fun x => A.v i * A.G (-unit5) i x, fun x => -A.v k * A.G unit5 k x,
    (shallow_G A _ _).mul _, (shallow_G A _ _).mul _,
    fun x t => congrArg (fun r => A.v i * r) (ci x t),
    fun x t => congrArg (fun r => -A.v k * r) (ck x t),
    A.v i • di, A.v k • dk', ?_, ?_, u, v, ?_, ?_⟩⟩
  · have z := hi (0 + (1:ℝ) • unit5)
    rw [ci, shifted_G, (shallow_G A _ _).at_zero, (shallow_G A _ _).at_zero,
      zero_add, one_mul, sub_zero, zero_add, one_smul] at z
    rw [LinearMap.smul_apply, smul_eq_mul, ← z, c]
  · have z := hk (0 + (1:ℝ) • unit5)
    have r := shifted_G A (-unit5) k 0 (-1)
    rw [neg_smul, smul_neg, neg_neg, one_smul, zero_add, (shallow_G A _ _).at_zero,
      zero_add, neg_one_mul] at r
    rw [ck, (shallow_G A _ _).at_zero, zero_add, one_smul, r, zero_sub, neg_neg] at z
    rw [LinearMap.smul_apply, smul_eq_mul, ← z, e]
  · intro x
    have ep := ha.split i k ai aa ne x
    rw [hrest, sum_pair hab, ← pu, ← pv] at ep
    have sc : rel (-A.v k * A.G unit5 k x) = -A.v k * pos (A.G unit5 k x) := by
      have c' := scalar (-A.v k) (A.G unit5 k x)
      rw [abs_of_nonneg (neg_nonneg.mpr vk.le), orient,
        ite_eq_right (not_lt.mpr (neg_nonneg.mpr vk.le)), one_mul] at c'
      exact c'
    change MaxSaturation.peak x = _
    rw [ep, LinearMap.smul_apply, smul_eq_mul, ← hi, sc]
    ring
  · intro x
    have em := hd.split k i dk dd ne.symm x
    rw [pair_comm k i, hrest, sum_pair hab, ← mu, ← mv] at em
    have sc : rel (A.v i * A.G (-unit5) i x) = A.v i * pos (A.G (-unit5) i x) := by
      have c' := scalar (A.v i) (A.G (-unit5) i x)
      rw [abs_of_nonneg vi.le, orient, ite_eq_right (not_lt.mpr vi.le), one_mul] at c'
      exact c'
    change MaxSaturation.peak x = _
    rw [em, LinearMap.smul_apply, smul_eq_mul, ← hk, sc]
    ring

theorem classify (h : ∀ x, A.homogeneous x = MaxSaturation.peak x) :
    Nonempty Single ∨ Nonempty Dual := by
  have hp : (∑ j, A.v j * rel (A.slope unit5 j)) = 1 := (A.diagonal h 1).1
  have hm : (∑ j, A.v j * rel (A.slope (-unit5) j)) = -1 := (A.diagonal h (-1)).1
  obtain ⟨⟨i,ai,vi⟩,⟨k,dk,vk⟩⟩ := heads hp hm
  by_cases aa : ∀ j, j ≠ i → A.slope unit5 j = 0
  · by_cases dd : ∀ j, j ≠ k → A.slope (-unit5) j = 0
    · exact .inr (dual_at A h ai vi dk vk aa dd)
    push Not at dd
    obtain ⟨j,e,ne⟩ := dd
    exact .inl (single_at A (Or.inr rfl) (A.atEnd h (-1)) e ne dk.ne')
  push Not at aa
  obtain ⟨j,e,ne⟩ := aa
  exact .inl (single_at A (Or.inl rfl) (A.atEnd h 1) e ne ai.ne')

theorem reduce (W : Fin p → X) (a : Fin p → ℝ) (U : Fin 4 → Fin p → ℝ)
    (b v : Fin 4 → ℝ) (c : ℝ)
    (works : ∀ x : X, ∃ i, (∀ j, x j ≤ x i) ∧
      (∑ j, v j * max 0 ((∑ k, U j k * max 0 ((∑ l, W k l * x l) + a k)) + b j)) + c = x i) :
    Nonempty Single ∨ Nonempty Dual := by
  let B : Net 5 p 4 := ⟨fun i => MaxSaturation.row (W i), U, v⟩
  have h (x : X) : B.eval a b c x = MaxSaturation.peak x := by
    obtain ⟨i,hi,eq⟩ := works x
    rw [MaxSaturation.peak_eq hi]
    simpa only [Net.eval, B, MaxSaturation.row_value, pos] using eq
  exact classify B (B.recession a b c h)

end MaxFive.Reduction
end
end

