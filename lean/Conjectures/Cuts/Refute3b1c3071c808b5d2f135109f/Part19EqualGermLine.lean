import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part03Jet
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part10RectNegativeSamples
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part17CaseFrameModel
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part18EqualMixedStep

/- EqualGermLine -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin

variable {m : Twin} {x : X} {L : (Fin 3 → ℝ) →ₗ[ℝ] X} {B l : ℝ}

namespace EqGerm

def row (l z : ℝ) : Fin 3 → ℝ := ![-l-1,z,1]
def pt (x : X) (L : (Fin 3 → ℝ) →ₗ[ℝ] X) (l t z : ℝ) := x + t • L (row l z)

private lemma row_mid (l z : ℝ) :
    row l z + row l (2*l+z) = row l (l+z) + row l (l+z) := by
  funext j
  fin_cases j <;> simp [row]
  ring

lemma pt_mid (x : X) (L : (Fin 3 → ℝ) →ₗ[ℝ] X) (l t z : ℝ) (f : Form X) :
    f (pt x L l t z) + f (pt x L l t (2*l+z)) = 2*f (pt x L l t (l+z)) := by
  have a := congrArg (fun d => f (L d)) (row_mid l z)
  simp only [map_add] at a
  simp only [pt,map_add,map_smul,smul_eq_mul]
  linear_combination t*a

def cost (m : Twin) (K B t : ℝ) :=
  m.v.s * (rel (B-t)-rel (B-t+m.v.s*K))

private lemma reverse {y : X} {M R K t z : ℝ} (h : m.EqPair 0 l) (hs : m.u.s = 1)
    (f : Sample m y M R K B) (w : m.u.w y = -K) (b : m.v.b y = t)
    (s : m.S (-y) = m.Ap (-y) + t*z + m.v.s*(B-t)) :
    m.p (-y)+m.q (-y) = rel (t*z)-rel (t*z-K) + cost m K B t := by
  obtain ⟨du,dv⟩ := deltas h hs w
  have vm : m.v.minus.g (-y) = B-t+m.v.s*K := by
    rw [m.v.b_apply,f.v] at b
    linarith only [b]
  have v : m.v.g (-y) = B-t := by
    change m.v.g (-y) - m.v.delta (-y) = _ at vm
    rw [map_neg,dv] at vm
    linarith only [vm]
  have u : m.u.g (-y) = t*z := by
    rw [S,hs,v] at s
    linarith only [s]
  have um : m.u.minus.g (-y) = t*z-K := by
    change m.u.g (-y) - m.u.delta (-y) = _
    rw [u,map_neg,du,neg_neg]
  rw [h.balance]
  change m.u.s*rel (m.u.g (-y)) - m.u.s*rel (m.u.minus.g (-y)) +
    (m.v.s*rel (m.v.g (-y)) - m.v.s*rel (m.v.minus.g (-y))) = _
  rw [u,v,um,vm,hs,cost]
  ring

variable (h : m.EqPair 0 l) (hs : m.u.s = 1) (hB : 0 ≠ B) (g : m.EqGerm x L B)

include h g
private lemma base :
    peak5 x = m.Ap x ∧ m.S x = m.Ap x ∧ m.S (-x) = m.Ap (-x) := by
  have u : m.u.w x = 0 := by rw [h.dec,g.b];ring
  have v := h.b_on' u
  rw [g.b,g.v] at v
  have e : m.v.g (-x) = 0 := by linarith only [v]
  refine ⟨?_,?_,?_⟩
  · rw [h.peak_on u,g.u,g.v,rel_of_nonpos (le_refl (0:ℝ))];ring
  · rw [S,g.u,g.v];ring
  rw [S,g.u',e];ring

include hs hB
/-- The perturbation size is chosen after the three test directions. -/
theorem samples : ∃ b : ℝ, ∀ z : ℝ, ∀ᶠ t : ℝ in 𝓝[>] 0,
    Sample m (pt x L l t (z+b)) (peak5 x) (t*(-l-1)) (t*l) (t*B) ∧
    m.p (-(pt x L l t (z+b))) + m.q (-(pt x L l t (z+b))) =
      rel (t*z)-rel (t*z-t*l) + cost m (t*l) (t*B) t := by
  obtain ⟨a,b,c⟩ := base h g
  obtain ⟨u,v,k⟩ := g.bot
  let w := v-u+m.v.s*(B-1)
  refine ⟨w,fun z => ?_⟩
  let d := row l (z+w)
  have d₀ : d 0 = -l-1 := rfl
  have d₁ : d 1 = z+w := rfl
  have d₂ : d 2 = 1 := rfl
  have hl : 0 < l := by simpa only [zero_add] using h.pos
  obtain ⟨i,j⟩ := g.top d d₂
  rw [d₀,rel_of_nonpos (by linarith only [hl] : -l-1 ≤ 0)] at i
  obtain ⟨_,jn,_⟩ := m.shN.jet x
  have p : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  filter_upwards [p,j,k d d₂,Jet.peak5 x (L d),
    (jn.tendsto (L d)).eventually_const_lt g.n] with t ht h₁ h₂ h₃ h₄
  let y := x+t • L d
  have e : m.v.b y = t := by
    unfold y
    rw [map_add,map_smul,g.dir,g.b,d₂,smul_eq_mul,mul_one,zero_add]
  have r : m.u.w y = -(t*l) := by rw [h.dec,e];ring
  have f : Sample m y (peak5 x) (t*(-l-1)) (t*l) (t*B) := by
    refine sample_of h hs r (mul_pos ht hl) (by linarith only [ht])
      (mul_ne_zero ht.ne' hB.symm) h₄ ?_ ?_ ?_
    · simpa only [i,mul_zero,add_zero] using h₃
    · change m.Ap (x+t • L d) = _
      rw [h₁.2,a];ring
    · change m.S (x+t • L d) = _
      rw [h₁.1,d₀,a,b]
  refine ⟨f,reverse h hs f r e ?_⟩
  change m.S (-y) = m.Ap (-y) + t*z + m.v.s*(t*B-t)
  have ny : -y = -x + t • -(L d) := by simp only [y,neg_add,smul_neg]
  rw [ny,h₂.1,h₂.2,c,d₁]
  unfold w
  ring

end EqGerm
end MaxFive.Twin
end
end

/- EqualGerm -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin

variable {m : Twin} {x : X} {L : (Fin 3 → ℝ) →ₗ[ℝ] X} {B l : ℝ}

namespace EqGerm

private lemma convex_loss {a b c : ℝ} (e : a+c = 2*b) :
    2 * rel (-b) ≤ rel (-a)+rel (-c) := by
  rcases le_total (-b) 0 with h|h
  · rw [rel_of_nonpos h,mul_zero]
    exact add_nonneg (rel_nonneg _) (rel_nonneg _)
  rw [rel_of_nonneg h]
  linarith only [e,le_rel (-a),le_rel (-c)]

/-- The two opposite losses are convex on any three such samples. -/
theorem mid_cost {y z : X} {M R K : ℝ}
    (a : Sample m x M R K B) (b : Sample m y M R K B) (c : Sample m z M R K B)
    (aff : ∀ f : Form X, f x + f z = 2*f y) :
    2 * (m.p (-y)+m.q (-y)) ≤ (m.p (-x)+m.q (-x)) + (m.p (-z)+m.q (-z)) := by
  obtain ⟨tx,nx⟩ := a.same b
  obtain ⟨tz,nz⟩ := c.same b
  obtain ⟨P,hp⟩ := m.shT.odd
  obtain ⟨Q,hq⟩ := m.shN.odd
  have t : m.T (-x) + m.T (-z) = 2*m.T (-y) := by
    linarith only [tx,tz,hp x,hp y,hp z,aff P]
  have n : m.N (-x) + m.N (-z) = 2*m.N (-y) := by
    linarith only [nx,nz,hq x,hq y,hq z,aff Q,aff m.α]
  unfold p q
  linarith only [convex_loss t,convex_loss n]

end EqGerm

/-- A strictly positive displacement creates a descending kink in the
sum of the losses at the opposite corner. Three equally spaced directions
suffice to contradict their midpoint inequality. -/
theorem EqPair.germ_impossible (h : m.EqPair 0 l) (hs : m.u.s = 1)
    (hB : 0 ≠ B) (g : m.EqGerm x L B) : False := by
  obtain ⟨b,a⟩ := EqGerm.samples h hs hB g
  have p : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  obtain ⟨t,ht,⟨s₀,h₀⟩,⟨s₁,h₁⟩,⟨s₂,h₂⟩⟩ :=
    (p.and ((a 0).and ((a l).and (a (2*l))))).exists
  simp only [zero_add] at s₀ h₀
  have k := EqGerm.mid_cost s₀ s₁ s₂ (EqGerm.pt_mid x L l t b)
  have kl : 0 < t*l := mul_pos ht (by simpa only [zero_add] using h.pos)
  rw [h₀,h₁,h₂,mul_zero,zero_sub,sub_self,rel_of_nonpos (le_refl (0:ℝ)),
    rel_of_nonpos (neg_nonpos.mpr kl.le),rel_of_nonneg kl.le,
    show t*(2*l)-t*l=t*l by ring,rel_of_nonneg kl.le,
    rel_of_nonneg (by linarith only [kl] : 0 ≤ t*(2*l))] at k
  linarith only [kl,k]

end MaxFive.Twin
end
end

/- EqualGermPoint -/
section
noncomputable section
namespace MaxFive.Twin.EqPair

variable {m : Twin} {x : X} {l : ℝ}

theorem germ_positive (h : m.EqPair 0 l) (hx : m.v.b x = 0)
    (xu : m.u.g x = 0) (xv : m.v.g x = 0) (a : m.Ap x = 1) (b : m.Ap (-x) = 1)
    (ub : m.u.b x = 0) : 0 < m.N x ∨ 0 < m.N (-x) := by
  have w : m.u.w x = 0 := by rw [h.dec,hx];ring
  have w' : m.u.w (-x) = 0 := by rw [map_neg,w,neg_zero]
  have u := h.b_on w
  have v := h.b_on' w
  rw [ub,xu,zero_sub] at u
  rw [hx,xv,zero_sub] at v
  have up : m.u.g (-x) = 0 := neg_eq_zero.mp u.symm
  have vp : m.v.g (-x) = 0 := neg_eq_zero.mp v.symm
  have p : rel (-m.T x) = 0 := (h.pq w).1
  have q : rel (-m.T (-x)) = 0 := (h.pq w').1
  simp only [Ap,xu,xv,up,vp,map_neg,mul_zero,sub_zero] at a b
  rcases lt_or_ge 0 (m.N x) with g|g
  · exact Or.inl g
  exact Or.inr (by linarith only [g,a,b,p,q,le_rel (-m.T x),le_rel (-m.T (-x))])

end MaxFive.Twin.EqPair
end
end

/- EqualAxis -/
section
noncomputable section
namespace MaxFive.Twin.EqReg
open Axis
variable {m : Twin} {r : ℝ} (R : m.EqReg)

include R

private theorem axis_sign (h : m.EqPair 0 r) : m.u.s = 1 := by
  have hw := (R.hw 0 1 0 0 (R.r*1)).mpr rfl
  have e := h.dec (R.C.x 0 1 0 0 (R.r*1))
  rw [hw,zero_mul,zero_sub,eq_comm,neg_eq_zero] at e
  have hr : 0 < r := by simpa using h.pos
  have hv := (mul_eq_zero.mp e).resolve_left hr.ne'
  have a := m.LS_apply (R.C.x 0 1 0 0 (R.r*1))
  rw [(R.local_odd h).2,(R.local_odd h).1,R.ub,hv,mul_zero] at a
  rcases m.u.sign with s|s
  · exact s
  rw [s] at a
  linarith only [a,R.hu]

private theorem axis_extension (h : m.EqPair 0 r) :
    ∃ A B : ℝ, (∀ d : X, m.L d = d (R.C.π 3) + d (R.C.π 2) - m.v.s * B * m.v.b d) ∧
      (∀ d : X, m.LS d = d (R.C.π 0) + d (R.C.π 1) + m.v.s * A * m.v.b d) := by
  obtain ⟨v,_,e⟩ := m.b_values 0 1
  have plane (w : X) (hw : m.v.b w = 0) :
      m.L w = w (R.C.π 3) + w (R.C.π 2) ∧ m.LS w = w (R.C.π 0) + w (R.C.π 1) := by
    have ew : m.u.w w = 0 := by rw [h.dec,hw,mul_zero,zero_mul,sub_zero]
    obtain ⟨c,d,a,b,z,rfl⟩ := R.C.x_surjective w
    rw [(R.hw c d a b z).mp ew,(R.local_odd h).1,(R.local_odd h).2,
      R.C.x0,R.C.x1,R.C.x2,R.C.x3]
    constructor <;> ring
  have split (w : X) := plane (w - m.v.b w • v) (by simp [e])
  refine ⟨m.v.s*(m.LS v - v (R.C.π 0) - v (R.C.π 1)),
    m.v.s*(v (R.C.π 3) + v (R.C.π 2) - m.L v),?_,?_⟩
  · intro w
    have hw := (split w).1
    simp only [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hw
    rcases m.v.sign with s|s <;> rw [s] <;> linarith only [hw]
  intro w
  have hw := (split w).2
  simp only [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hw
  rcases m.v.sign with s|s <;> rw [s] <;> linarith only [hw]

private theorem axis_onto (h : m.EqPair 0 r) (a b c d e : ℝ) :
    ∃ v : X, v (R.C.π 0) = a ∧ v (R.C.π 1) = b ∧ v (R.C.π 3) = c ∧
      v (R.C.π 2) = d ∧ m.v.b v = e := by
  have ne : m.v.b R.C.Z ≠ 0 := by
    intro he
    exact R.hz (by rw [h.dec,he,mul_zero,zero_mul,sub_zero])
  let v := R.C.raw a b d c 0
  refine ⟨v + ((e - m.v.b v) / m.v.b R.C.Z) • R.C.Z,?_,?_,?_,?_,?_⟩
  · simp [v,Chart.Z,Chart.x,Chart.raw]
  · simp [v,Chart.Z,Chart.x,Chart.raw]
  · simp [v,Chart.Z,Chart.x,Chart.raw]
  · simp [v,Chart.Z,Chart.x,Chart.raw]
  rw [map_add,map_smul,smul_eq_mul,div_mul_cancel₀ _ ne]
  ring

def axisCenter := R.C.x 0 0 1 (-1) 0

private lemma axis_center_coords :
    R.axisCenter (R.C.π 0) = 1 ∧ R.axisCenter (R.C.π 1) = -1 ∧
    R.axisCenter (R.C.π 2) = -1 ∧ R.axisCenter (R.C.π 3) = 1 ∧
    -1 < R.axisCenter (R.C.π 4) ∧ R.axisCenter (R.C.π 4) < 1 := by
  rw [axisCenter,R.C.x0,R.C.x1,R.C.x2,R.C.x3,R.C.x4]
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  constructor <;> linarith only [R.C.beta_nonneg,R.C.beta_le_alpha,R.reg]

private lemma axis_peaks :
    peak5 R.axisCenter = 1 ∧ peak5 (-R.axisCenter) = 1 ∧
    (∀ d : X, peakJet R.axisCenter d = max (d (R.C.π 0)) (d (R.C.π 3))) ∧
    (∀ d : X, peakJet (-R.axisCenter) d = max (d (R.C.π 1)) (d (R.C.π 2))) := by
  obtain ⟨a,b,c,d,e,f⟩ := R.axis_center_coords
  have hi : ∀ i, i ≠ R.C.π 0 → i ≠ R.C.π 3 → R.axisCenter i < R.axisCenter (R.C.π 0) := by
    intro i h k
    obtain ⟨j,rfl⟩ := R.C.π.surjective i
    rw [a]
    fin_cases j
    · exact (h rfl).elim
    · change R.axisCenter (R.C.π 1) < 1
      rw [b]
      norm_num
    · change R.axisCenter (R.C.π 2) < 1
      rw [c]
      norm_num
    · exact (k rfl).elim
    · exact f
  have lo : ∀ i, i ≠ R.C.π 1 → i ≠ R.C.π 2 → (-R.axisCenter) i < (-R.axisCenter) (R.C.π 1) := by
    intro i h k
    obtain ⟨j,rfl⟩ := R.C.π.surjective i
    rw [Pi.neg_apply,Pi.neg_apply,neg_lt_neg_iff,b]
    fin_cases j
    · change -1 < R.axisCenter (R.C.π 0)
      rw [a]
      norm_num
    · exact (h rfl).elim
    · exact (k rfl).elim
    · change -1 < R.axisCenter (R.C.π 3)
      rw [d]
      norm_num
    · exact e
  have neg : (-R.axisCenter) (R.C.π 1) = (-R.axisCenter) (R.C.π 2) := by simp [b,c]
  refine ⟨?_,?_,congrFun (peakJet_two (a.trans d.symm) hi),congrFun (peakJet_two neg lo)⟩
  · refine (peak5_eq (i := R.C.π 0) ?_).trans a
    intro i
    by_cases h : i = R.C.π 0
    · rw [h]
    by_cases k : i = R.C.π 3
    · rw [k,d,a]
    exact (hi i h k).le
  refine (peak5_eq (i := R.C.π 1) ?_).trans (by simp [b])
  intro i
  by_cases h : i = R.C.π 1
  · rw [h]
  by_cases k : i = R.C.π 2
  · rw [k,neg]
  exact (lo i h k).le

theorem axis_frame (h : m.EqPair 0 r) :
    ∃ F : Frame m r, F.z = R.axisCenter ∧ F.i = R.C.π 0 ∧ F.j = R.C.π 1 ∧
      F.k = R.C.π 3 ∧ F.l = R.C.π 2 := by
  obtain ⟨t,b,p,n⟩ := R.axis_peaks
  obtain ⟨A,B,hA,hS⟩ := R.axis_extension h
  obtain ⟨u,w⟩ := (m.V_iff_b _).mp (R.C.x_kernel 0 1 (-1))
  exact ⟨⟨h,R.axis_sign h,R.C.π 0,R.C.π 1,R.C.π 3,R.C.π 2,R.axisCenter,
    A,B,w,u,t,b,p,n,hA,hS,R.axis_onto h⟩,rfl,rfl,rfl,rfl,rfl⟩

end MaxFive.Twin.EqReg
end

noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.Axis.Frame

variable {m : Twin} {r : ℝ} (F : Frame m r)

lemma section_map :
    ∃ L : (Fin 3 → ℝ) →ₗ[ℝ] X, ∀ d,
      L d F.i = d 0 ∧ L d F.j = -(d 1) ∧ L d F.k = 0 ∧ L d F.l = 0 ∧ m.v.b (L d) = d 2 := by
  obtain ⟨x,xi,xj,xk,xl,xh⟩ := F.onto 1 0 0 0 0
  obtain ⟨y,yi,yj,yk,yl,yh⟩ := F.onto 0 (-1) 0 0 0
  obtain ⟨h,hi,hj,hk,hl,hh⟩ := F.onto 0 0 0 0 1
  let L : (Fin 3 → ℝ) →ₗ[ℝ] X :=
    { toFun := fun d => d 0 • x + d 1 • y + d 2 • h
      map_add' := by
        intro a b
        simp only [Pi.add_apply,add_smul]
        abel
      map_smul' := by
        intro a b
        simp only [Pi.smul_apply,smul_eq_mul,smul_add,smul_smul,RingHom.id_apply] }
  refine ⟨L,fun d => ?_⟩
  change (d 0 • x + d 1 • y + d 2 • h) F.i = _ ∧
    (d 0 • x + d 1 • y + d 2 • h) F.j = _ ∧
    (d 0 • x + d 1 • y + d 2 • h) F.k = _ ∧
    (d 0 • x + d 1 • y + d 2 • h) F.l = _ ∧
    m.v.b (d 0 • x + d 1 • y + d 2 • h) = _
  simp [xi,xj,xk,xl,xh,yi,yj,yk,yl,yh,hi,hj,hk,hl,hh]

theorem germ (n : 0 < m.N F.z) :
    ∃ L : (Fin 3 → ℝ) →ₗ[ℝ] X, m.EqGerm F.z L F.B := by
  obtain ⟨L,hL⟩ := F.section_map
  obtain ⟨D,jA,_⟩ := m.shAp.jet F.z
  obtain ⟨G,jS,_⟩ := m.shS.jet F.z
  obtain ⟨D',jA',_⟩ := m.shAp.jet (-F.z)
  obtain ⟨G',jS',_⟩ := m.shS.jet (-F.z)
  refine ⟨L,n,F.zero.1,F.zero.2,F.w,F.rev.zero.1,fun d => (hL d).2.2.2.2,?_,?_⟩
  · intro d hd
    obtain ⟨i,_,k,_,h⟩ := hL d
    constructor
    · rw [F.pos,i,k,rel,max_comm]
    filter_upwards [jS (L d),jA (L d)] with t hs ha
    rw [hs,ha,F.fullS jS,F.fullA jA,h,hd,i,k,rel_of_nonneg zero_le_one,
      rel_of_nonpos (neg_nonpos.mpr zero_le_one)]
    constructor <;> ring
  refine ⟨-m.v.s * F.A,0,fun d hd => ?_⟩
  obtain ⟨_,j,_,l,h⟩ := hL d
  have a := F.rev.fullA jA' (-(L d))
  have b := F.rev.fullS jS' (-(L d))
  change D' (-(L d)) = -L d F.l - m.v.s * F.B * rel (m.v.b (-(L d))) at a
  change G' (-(L d)) = -L d F.j - m.v.s * F.A * rel (-m.v.b (-(L d))) at b
  rw [map_neg,h,hd,l,rel_of_nonpos (neg_nonpos.mpr zero_le_one)] at a
  rw [map_neg,h,hd,j,neg_neg,neg_neg,rel_of_nonneg zero_le_one] at b
  filter_upwards [jS' (-(L d)),jA' (-(L d))] with t hs ha
  rw [hs,ha,a,b]
  constructor <;> ring

end MaxFive.Twin.Axis.Frame
end

noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin
variable {m : Twin} {r : ℝ}

namespace Axis.Frame
variable (F : Frame m r)

lemma vanish (n : 0 < m.N F.z) : F.B = 0 := by
  by_contra h
  obtain ⟨L,g⟩ := F.germ n
  exact F.eq.germ_impossible F.sign (Ne.symm h) g

theorem no_correction : F.B = 0 := by
  rcases F.eq.germ_positive F.w F.zero.1 F.zero.2 F.Ap F.rev.Ap F.u with a|a
  · exact F.vanish a
  exact F.rev.vanish a

end Axis.Frame

namespace EqReg
variable (R : m.EqReg)

/-- For an equal displacement supported on the second coordinate, the
strict double tie supplies both signs and eliminates both odd corrections. -/
theorem axis_odd (h : m.EqPair 0 r) : R.Good := by
  obtain ⟨F,z,i,j,k,l⟩ := R.axis_frame h
  have b := F.no_correction
  have a : F.A = 0 := F.flip.no_correction
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  refine ⟨?_,?_,?_,?_⟩
  · intro v
    rw [F.oddA,b,k,l,mul_zero,zero_mul,sub_zero,add_comm]
  · intro v
    rw [F.oddS,a,i,j,mul_zero,zero_mul,add_zero]
  · have hd : m.v.b R.C.S = 0 := ((m.V_iff_b _).mp (R.C.x_kernel 0 1 0)).2
    have hx : 0 < F.x R.C.S := by rw [F.x_apply,i,k,Chart.S,R.C.x0,R.C.x3]; norm_num
    obtain ⟨t,ht,e⟩ := (hp.and (F.pos_witness hd hx)).exists
    have p : F.z + t • R.C.S = R.C.x 0 0 (1+t) (-1) 0 := by
      rw [z,axisCenter,Chart.S,← R.C.x_smul,← R.C.x_add]
      simp
    rw [p] at e
    refine ⟨1+t,-1,?_,e⟩
    rw [abs_neg,abs_one,abs_of_pos (by linarith only [ht] : 0 < 1+t)]
    linarith only [ht]
  have hd : m.v.b (-R.C.T) = 0 := by
    rw [map_neg,neg_eq_zero]
    exact ((m.V_iff_b _).mp (R.C.x_kernel 0 0 1)).2
  have hx : F.x (-R.C.T) < 0 := by
    rw [map_neg,F.x_apply,i,k,Chart.T,R.C.x0,R.C.x3]
    norm_num
  obtain ⟨t,ht,e⟩ := (hp.and (F.neg_witness hd hx)).exists
  have p : F.z + t • -R.C.T = R.C.x 0 0 1 (-1 + -t) 0 := by
    rw [z,axisCenter,Chart.T,smul_neg,← neg_smul,← R.C.x_smul,← R.C.x_add]
    simp
  rw [p] at e
  refine ⟨1,-1 + -t,?_,e⟩
  rw [abs_one,abs_of_neg (by linarith only [ht] : -1 + -t < 0)]
  linarith only [ht]

end EqReg
end MaxFive.Twin
end
end

/- EqualOdd -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.EqPlane
open Horizontal (Plane axis coord)
variable {α β r : ℝ} {f D : Plane → ℝ}

def upper (y : Plane) := max (y 0 + y 1) (-y 0 + -y 2)
def lower (y : Plane) := max (-y 0 + y 1) (y 0 + -y 2)
def normal : Plane := ![1,0,0]

private theorem axis_pair (ha : -1 < α-β) (hb : α-β < 1) (r : ℝ) :
    top α β r axis = 1 ∧ top α β r (-axis) = 1 ∧
    Jet (top α β r) axis upper ∧ Jet (fun x => top α β r (-x)) axis lower := by
  have u : extra α β r axis < 1 := by
    simpa [extra_apply,axis,sub_eq_add_neg] using hb
  have v : extra α β r (-axis) < 1 := by
    rw [map_neg]
    have e : extra α β r axis = α-β := by simp [extra_apply,axis,sub_eq_add_neg]
    linarith only [e,ha]
  have p : max (axis 0 + |axis 1|) (-axis 0 + |axis 2|) = 1 := by norm_num [axis]
  have q : max ((-axis) 0 + |(-axis) 1|) (-(-axis) 0 + |(-axis) 2|) = 1 := by norm_num [axis]
  refine ⟨by rw [top,← extra_apply,p,max_eq_left u.le],
    by rw [top,← extra_apply,q,max_eq_left v.le],?_,?_⟩
  · have a := Jet.lin (z := axis) (coord 0)
    have b := (Jet.lin (z := axis) (coord 1)).abs_of_pos (by norm_num [axis,coord])
    have c := (Jet.lin (z := axis) (coord 2)).abs_of_neg (by norm_num [axis,coord])
    exact ((a.add b).max_eq (a.neg.add c) (by norm_num [axis,coord])).max_left
      (Jet.lin (extra α β r)) (show extra α β r axis < max (axis 0 + |axis 1|) (-axis 0 + |axis 2|)
        by rw [p]; exact u)
  · have a := Jet.lin (z := -axis) (coord 0)
    have b := (Jet.lin (z := -axis) (coord 1)).abs_of_neg (by norm_num [axis,coord])
    have c := (Jet.lin (z := -axis) (coord 2)).abs_of_pos (by norm_num [axis,coord])
    have j := ((a.add b).max_eq (a.neg.add c) (by norm_num [axis,coord])).max_left
      (Jet.lin (extra α β r)) (show extra α β r (-axis) <
        max ((-axis) 0 + |(-axis) 1|) (-(-axis) 0 + |(-axis) 2|) by rw [q]; exact v)
    convert j.comp_neg using 1
    · rfl
    · funext x
      simp only [lower,coord,LinearMap.proj_apply,Pi.neg_apply,neg_neg]

private theorem force_dir (ha : -1 < α-β) (hb : α-β < 1)
    (H : Forced α β r (-2) f) (ho : ∀ y : Plane, f y - f (-y) = 2*y 0)
    (hj : Jet f axis D) (y : Plane) (w : ℝ) (e : upper y - lower y ≠ -2*y 0)
    (a : (0 < y 0 ∧ upper y = w) ∨ (y 0 < 0 ∧ lower y + 2*y 0 = w)) :
    f axis = 1 ∧ D y = w := by
  obtain ⟨p,q,hp,hq⟩ := axis_pair ha hb r
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, f (axis+t • y) = top α β r axis + t*w := by
    filter_upwards [hp y,hq y,eventually_mem_nhdsWithin] with t kp kq ht
    have ht' : 0 < t := ht
    let x := axis+t • y
    have d : x 0 = t*y 0 := by
      simp only [x,Pi.add_apply,Pi.smul_apply,smul_eq_mul,show axis 0 = 0 from rfl,zero_add]
    rw [p] at kp ⊢
    rw [q] at kq
    have hn : top α β r x - top α β r (-x) ≠ -2*x 0 := by
      rw [d,kp,kq]
      exact fun l => e (mul_left_cancel₀ ht'.ne' (by linarith only [l]))
    rcases a with ⟨hy,hw⟩ | ⟨hy,hw⟩
    · have hx : 0 < x 0 := by rw [d]; exact mul_pos ht' hy
      rw [H x hx hn,← hw,kp]
    · have hx : 0 < (-x) 0 := by
        rw [Pi.neg_apply,d]
        exact neg_pos.mpr (mul_neg_of_pos_of_neg ht' hy)
      have k := H (-x) hx (by
        rw [neg_neg,Pi.neg_apply]
        exact fun l => hn (by linarith only [l]))
      have l := ho x
      rw [k,d,kq] at l
      change f x = _
      rw [← hw]
      linarith only [l]
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hw : Tendsto (fun t : ℝ => top α β r axis + t*w) (𝓝[>] 0) (𝓝 (top α β r axis)) := by
    simpa using (tendsto_const_nhds (x := top α β r axis)).add
      (ht.mul (tendsto_const_nhds (x := w)))
  have b := tendsto_nhds_unique (hj.tendsto y) (hw.congr' (he.mono fun _ e => e.symm))
  obtain ⟨t,ht',u,v⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from
    eventually_mem_nhdsWithin).and ((hj y).and he)).exists
  rw [b] at u
  exact ⟨b.trans p,mul_left_cancel₀ ht'.ne' (add_left_cancel (u.symm.trans v))⟩

private theorem along_skew (ha : -1 < α-β) (hb : α-β < 1)
    (H : Forced α β r (-2) f) (ho : ∀ y : Plane, f y - f (-y) = 2*y 0)
    (hj : Jet f axis D) (hs : Shallow D) : D skew = 1 := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have v : Tendsto (fun t : ℝ => skew+t • normal) (𝓝[>] 0) (𝓝 skew) := by
    simpa using (tendsto_const_nhds (x := skew)).add (ht.smul (tendsto_const_nhds (x := normal)))
  have u : Tendsto (fun t : ℝ => t+1) (𝓝[>] 0) (𝓝 1) := by
    simpa using ht.add (tendsto_const_nhds (x := (1:ℝ)))
  apply tendsto_nhds_unique (hs.cont.continuousAt.tendsto.comp v)
  apply u.congr'
  filter_upwards [eventually_mem_nhdsWithin] with t h
  have ht' : 0 < t := h
  have a : upper (skew+t • normal) = t+1 := by
    rw [upper,max_eq_left (by simp [skew,normal]; linarith only [ht'])]
    simp [skew,normal]
  have b : lower (skew+t • normal) < t+1+2*t := by
    rw [lower,max_lt_iff]
    constructor <;> simp [skew,normal] <;> linarith only [ht']
  have c : (skew+t • normal) 0 = t := by simp [skew,normal]
  exact (force_dir ha hb H ho hj (skew+t • normal) (t+1) (by rw [a,c]; linarith only [b])
    (.inl ⟨by rw [c]; exact ht',a⟩)).2.symm

theorem Forced.strict (H : Forced α β r (-2) f) (ha : -1 < α-β) (hb : α-β < 1)
    (hf : Shallow f) (ho : ∀ y : Plane, f y - f (-y) = 2*y 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      f (axis+t • -skew) ≠ top α β r (axis+t • -skew) := by
  obtain ⟨D,hj,hs⟩ := hf.jet axis
  have a := force_dir ha hb H ho hj normal 1
    (by norm_num [upper,lower,normal]) (.inl (by norm_num [upper,normal]))
  have b := force_dir ha hb H ho hj (-normal) (-1)
    (by norm_num [upper,lower,normal]) (.inr (by norm_num [lower,normal]))
  have c := force_dir ha hb H ho hj (normal+skew) 2
    (by norm_num [upper,lower,normal,skew]) (.inl (by norm_num [upper,normal,skew]))
  have d := force_dir ha hb H ho hj (-(normal+skew)) (-2)
    (by norm_num [upper,lower,normal,skew]) (.inr (by norm_num [lower,normal,skew]))
  obtain ⟨L,hL⟩ := hs.odd
  have e := hL (normal+skew)
  rw [map_add,c.2,d.2] at e
  have n := along_skew ha hb H ho hj hs
  have v : D (-skew) = -1 := by
    linarith only [e,hL normal,hL skew,a.2,b.2,n]
  obtain ⟨p,_,hp,_⟩ := axis_pair ha hb r
  filter_upwards [hj (-skew),hp (-skew),eventually_mem_nhdsWithin] with t u w ht
  rw [u,w,p,a.1,v,show upper (-skew) = 0 by norm_num [upper,skew]]
  linarith only [show 0 < t from ht]

end MaxFive.EqPlane

namespace MaxFive
namespace PairGate

lemma inactive_near {u : PairGate} {z : X} (hg : u.g z < 0) (hb : u.b z = 0) :
    ∀ᶠ x in 𝓝 z, u.val x - u.minus.val (-x) = 0 := by
  have ha : u.minus.g (-z) < 0 := by
    rw [u.b_apply] at hb
    linarith only [hg,hb]
  have hc : Continuous (fun x => u.minus.g (-x)) := u.minus.sh.cont.comp continuous_neg
  filter_upwards [u.sh.cont.continuousAt.eventually_lt_const hg,
    hc.continuousAt.eventually_lt_const ha] with x hx hy
  rw [Gate.val,Gate.val,rel_of_nonpos hx.le,rel_of_nonpos hy.le,mul_zero,mul_zero,sub_zero]

lemma inactive_at {u : PairGate} {x : X} (hb : u.b x = 0) :
    u.val x - u.minus.val (-x) = 0 := by
  rw [u.b_apply] at hb
  rw [Gate.val,Gate.val,sub_eq_zero.mp hb]
  exact sub_self _

end PairGate

namespace Twin.EqPair
variable {m : Twin} {k l : ℝ} {z : X} {i j : Fin 5}

private lemma min_near (hj : ∀ a, a ≠ j → z j < z a) :
    ∀ᶠ x in 𝓝 z, peak5 (-x) = -x j := by
  have hn : ∀ᶠ x in 𝓝 z, ∀ a, a ≠ j → x j < x a := by
    refine eventually_all.mpr fun a => ?_
    by_cases e : a = j
    · exact Eventually.of_forall fun _ h => (h e).elim
    have c (i : Fin 5) : ContinuousAt (fun x : X => x i) z := (continuous_apply i).continuousAt
    have h := (c j).eventually_lt (c a) (hj a e)
    exact h.mono fun _ k _ => k
  filter_upwards [hn] with x hx
  apply peak5_eq (i := j)
  intro a
  by_cases e : a = j
  · rw [e]
  exact (neg_lt_neg (hx a e)).le

private lemma extend_bound (w b L : Form X) (hb : b z = 0) (hw : w z = 0)
    (hj : ∀ a, a ≠ j → z j < z a)
    (he : ∀ x, w x = 0 → L x = x i + x j)
    (ha : ∃ y, b y = 0 ∧ w y ≠ 0)
    (bound : ∀ᶠ x in 𝓝 z, b x = 0 → peak5 x - peak5 (-x) ≤ L x) :
    ∀ x, L x = x i + x j := by
  have low (y : X) (by0 : b y = 0) : y i + y j ≤ L y := by
    obtain ⟨t,ht,h₁,h₂⟩ := small_step ((min_near hj).and bound) y
    have h := h₂ (by simp [hb,by0])
    rw [h₁] at h
    have g := peak5_ge (z+t • y) i
    simp only [Pi.add_apply,Pi.smul_apply,map_add,map_smul,smul_eq_mul,he z hw] at h g
    exact le_of_mul_le_mul_left (by linarith only [h,g]) ht
  obtain ⟨y,hy,wy⟩ := ha
  have h₁ := low y hy
  have h₂ := low (-y) (by simp [hy])
  rw [Pi.neg_apply,Pi.neg_apply,map_neg] at h₂
  have e : L y = y i + y j := by linarith only [h₁,h₂]
  intro x
  have f := he (x - (w x / w y) • y)
    (by rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ wy,sub_self])
  rw [map_sub,map_smul,smul_eq_mul,e] at f
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at f
  linarith only [f]

theorem extend_L (h : m.EqPair k l) (hk : 0 < k) (hl : 0 < l)
    (hz : z ∈ m.oddData.V) (hg : m.u.g z < 0 ∨ m.v.g z < 0)
    (hj : ∀ a, a ≠ j → z j < z a)
    (he : ∀ x, m.u.w x = 0 → m.L x = x i + x j) :
    ∀ x, m.L x = x i + x j := by
  obtain ⟨hu,hv⟩ := (m.V_iff_b _).mp hz
  have hw := LinearMap.mem_ker.mp (h.V_le hz)
  have bd (x : X) (p : m.u.val x - m.u.minus.val (-x) = 0)
      (q : m.v.val x - m.v.minus.val (-x) = 0) : peak5 x - peak5 (-x) ≤ m.L x := by
    linarith only [m.cross x,m.p_nonneg x,m.q_nonneg (-x),p,q]
  rcases hg with e|e
  · obtain ⟨y,hy,ey⟩ := m.b_values 1 0
    have wy : m.u.w y ≠ 0 := by rw [h.dec,hy,ey,mul_one,mul_zero,sub_zero]; exact hk.ne'
    apply extend_bound _ _ _ hv hw hj he ⟨y,ey,wy⟩
    filter_upwards [PairGate.inactive_near e hu] with x hx
    exact fun a => bd x hx (PairGate.inactive_at a)
  obtain ⟨y,hy,ey⟩ := m.b_values 0 1
  have wy : m.u.w y ≠ 0 := by rw [h.dec,hy,ey,mul_one,mul_zero,zero_sub]; exact neg_ne_zero.mpr hl.ne'
  apply extend_bound _ _ _ hu hw hj he ⟨y,hy,wy⟩
  filter_upwards [PairGate.inactive_near e hv] with x hx
  exact fun a => bd x (PairGate.inactive_at a) hx

theorem extend_LS (h : m.EqPair k l) (hk : 0 < k) (hl : 0 < l)
    (hz : z ∈ m.oddData.V) (hg : 0 < m.u.g z ∨ 0 < m.v.g z)
    (hj : ∀ a, a ≠ j → z j < z a)
    (he : ∀ x, m.u.w x = 0 → m.LS x = x i + x j) :
    ∀ x, m.LS x = x i + x j := by
  have eq (x : X) : m.flipBoth.L x = m.LS x := by
    rw [← h.flip.oddA,m.flipBoth_Ap,m.flipBoth_Ap,h.oddS]
  have g : m.flipBoth.u.g z < 0 ∨ m.flipBoth.v.g z < 0 :=
    hg.imp neg_neg_of_pos neg_neg_of_pos
  have e (x : X) (wx : m.flipBoth.u.w x = 0) : m.flipBoth.L x = x i + x j := by
    rw [m.flipBoth_w,LinearMap.neg_apply,neg_eq_zero] at wx
    rw [eq,he x wx]
  intro x
  rw [← eq]
  exact h.flip.extend_L hk hl (by rw [m.flipBoth_V]; exact hz) g hj e x

end Twin.EqPair

namespace Twin.EqReg
open Horizontal (axis)
open EqPlane (skew)
variable {m : Twin} {k l : ℝ} (R : m.EqReg)

private lemma pos_witness (h : m.EqPair k l) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
    (0 < m.u.g (R.C.x 0 0 (-1) (1-t) 0) ∨ 0 < m.v.g (R.C.x 0 0 (-1) (1-t) 0)) := by
  have H := R.force_back h
  rw [(R.slopes h).2] at H
  have ho (y : Horizontal.Plane) : m.Ap (R.back y) - m.Ap (R.back (-y)) = 2*y 0 := by
    rw [map_neg,h.oddA,R.back_apply,(R.local_odd h).1]
    ring
  have e := H.strict (by linarith only [R.C.beta_nonneg,R.reg])
    (by linarith only [R.C.beta_le_alpha]) (m.shAp.comp R.back) ho
  have lt : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht,ht',ne⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from
    eventually_mem_nhdsWithin).and (lt.and e)).exists
  rw [← R.back_peak] at ne
  have eq : R.back (axis+t • -skew) = R.C.x 0 0 (-1) (1-t) 0 := by
    simp only [R.back_apply,Pi.add_apply,Pi.smul_apply,Pi.neg_apply,smul_eq_mul,
      show axis 0 = 0 from rfl,show axis 1 = 1 from rfl,show axis 2 = -1 from rfl,
      show skew 0 = 0 from rfl,show skew 1 = 1 from rfl,show skew 2 = 0 from rfl,
      neg_zero,mul_zero,add_zero,mul_neg_one,sub_eq_add_neg]
  rw [eq] at ne
  have w := R.back_mem (axis+t • -skew)
  rw [eq] at w
  refine ⟨t,ht,ht',?_⟩
  by_contra! bad
  exact ne (h.peak_nonpos w bad.1 bad.2).symm

private lemma neg_witness (h : m.EqPair k l) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
    (m.u.g (R.C.x 0 0 (1-t) (-1) 0) < 0 ∨ m.v.g (R.C.x 0 0 (1-t) (-1) 0) < 0) := by
  have H := R.force_front h
  rw [(R.slopes h).1] at H
  have ho (y : Horizontal.Plane) : m.S (R.front y) - m.S (R.front (-y)) = 2*y 0 := by
    rw [map_neg,h.oddS,R.front_apply,(R.local_odd h).2,mul_zero,zero_add]
  have e := H.strict (by linarith only [R.C.beta_le_alpha])
    (by linarith only [R.C.beta_nonneg,R.reg]) (m.shS.comp R.front) ho
  have lt : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht,ht',ne⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from
    eventually_mem_nhdsWithin).and (lt.and e)).exists
  rw [← R.front_peak] at ne
  have eq : R.front (axis+t • -skew) = R.C.x 0 0 (1-t) (-1) 0 := by
    simp only [R.front_apply,Pi.add_apply,Pi.smul_apply,Pi.neg_apply,smul_eq_mul,
      show axis 0 = 0 from rfl,show axis 1 = 1 from rfl,show axis 2 = -1 from rfl,
      show skew 0 = 0 from rfl,show skew 1 = 1 from rfl,show skew 2 = 0 from rfl,
      neg_zero,mul_zero,add_zero,mul_neg_one,sub_eq_add_neg]
  rw [eq] at ne
  have w := R.front_mem (axis+t • -skew)
  rw [eq] at w
  refine ⟨t,ht,ht',?_⟩
  by_contra! bad
  exact ne (h.peak_nonneg w bad.1 bad.2).symm

private lemma pos_min {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    ∀ a, a ≠ R.C.π 0 →
      R.C.x 0 0 (-1) (1-t) 0 (R.C.π 0) < R.C.x 0 0 (-1) (1-t) 0 a := by
  intro a ha
  rcases ClipChart.places R.C a with rfl|rfl|rfl|rfl|rfl
  · exact (ha rfl).elim
  · norm_num [R.C.x0,R.C.x1]
  · rw [R.C.x0,R.C.x2]; linarith only [ht']
  · rw [R.C.x0,R.C.x3]; linarith only [ht]
  · rw [R.C.x0,R.C.x4]
    linarith only [R.reg,mul_nonneg R.C.beta_nonneg (sub_nonneg.mpr ht'.le)]

private lemma neg_min {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    ∀ a, a ≠ R.C.π 2 →
      R.C.x 0 0 (1-t) (-1) 0 (R.C.π 2) < R.C.x 0 0 (1-t) (-1) 0 a := by
  intro a ha
  rcases ClipChart.places R.C a with rfl|rfl|rfl|rfl|rfl
  · rw [R.C.x2,R.C.x0]; linarith only [ht']
  · rw [R.C.x2,R.C.x1]; linarith only [ht]
  · exact (ha rfl).elim
  · norm_num [R.C.x2,R.C.x3]
  · rw [R.C.x2,R.C.x4]
    linarith only [R.C.beta_le_half,mul_nonneg R.C.alpha_nonneg (sub_nonneg.mpr ht'.le)]

theorem global_odd (h : m.EqPair k l) (hk : 0 < k) (hl : 0 < l) : R.Good := by
  obtain ⟨s,hs,hs',p⟩ := R.pos_witness h
  obtain ⟨t,ht,ht',n⟩ := R.neg_witness h
  have e (x) (hw : m.u.w x = 0) :
      m.L x = x (R.C.π 3) + x (R.C.π 2) ∧
      m.LS x = x (R.C.π 1) + x (R.C.π 0) := by
    obtain ⟨c,d,a,b,z,rfl⟩ := R.C.x_surjective x
    rw [(R.hw _ _ _ _ _).mp hw,(R.local_odd h).1,(R.local_odd h).2,R.C.x0,R.C.x1,
      R.C.x2,R.C.x3]
    constructor <;> ring
  refine ⟨?_,?_,⟨-1,1-s,?_,p⟩,⟨1-t,-1,?_,n⟩⟩
  · intro x
    rw [add_comm]
    exact h.extend_L hk hl (R.C.x_kernel _ _ _) n (R.neg_min ht ht')
      (fun y hy => (e y hy).1) x
  · intro x
    rw [add_comm]
    exact h.extend_LS hk hl (R.C.x_kernel _ _ _) p (R.pos_min hs hs')
      (fun y hy => (e y hy).2) x
  · rw [abs_neg,abs_one,abs_of_pos (sub_pos.mpr hs')]
    linarith only [hs]
  · rw [abs_neg,abs_one,abs_of_pos (sub_pos.mpr ht')]
    linarith only [ht]

end Twin.EqReg
end MaxFive
end
end

/- NonalignCone -/
section
noncomputable section
open Filter Finset
open scoped Topology
namespace MaxFive

namespace Nonalign

variable {F : X → ℝ} {w b : Form X}

/-- Lowering at most two coordinates leaves a triple tie. Such a point
cannot be in an open region of agreement with a shallow function. -/
theorem no_two_drops (hf : Shallow F) (i j : Fin 5) {z : X}
    (hz : ∀ k, z k ≤ 0) (he : ∀ k, k ≠ i → k ≠ j → z k = 0)
    (near : ∀ᶠ x in 𝓝 z, peak5 x = F x) : False := by
  let S := (univ.erase i).erase j
  have hs : 2 < S.card := by
    have h := pred_card_le_card_erase (s := univ.erase i) (a := j)
    have hc : (univ.erase i).card = 4 := by simp
    rw [hc] at h
    exact h
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := two_lt_card_iff.mp hs
  have high (k : Fin 5) (hk : k ∈ S) : z k = fullPeak z := by
    have h := he k (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1
    exact (fullPeak_eq (fun l => (hz l).trans_eq h.symm)).symm
  obtain ⟨D,hD,hS⟩ := hf.jet z
  apply peakJet_not_shallow (high _ ha) (high _ hb) (high _ hc) hab hac hbc
  rw [((Jet.peak5 z).congr near).unique hD]
  exact hS

private theorem drop_det (hf : Shallow F)
    (near : ∀ z : X, w z = 0 → b z < 0 →
      ∀ᶠ x in 𝓝 z, 0 < w x → peak5 x = F x)
    {i j : Fin 5} (hi : w (e5 i) < 0) (hj : 0 ≤ w (e5 j)) :
    0 ≤ w (e5 i) * b (e5 j) - w (e5 j) * b (e5 i) := by
  by_contra! h
  let z := w (e5 i) • e5 j - w (e5 j) • e5 i
  have hw : w z = 0 := by
    simp only [z,map_sub,map_smul,smul_eq_mul]
    ring
  have hb : b z < 0 := by simpa only [z,map_sub,map_smul,smul_eq_mul] using h
  have hpos (t : ℝ) (ht : 0 < t) : 0 < w (z+t•(-e5 i)) := by
    rw [map_add,hw,zero_add,map_smul,map_neg,smul_eq_mul]
    exact mul_pos ht (neg_pos.mpr hi)
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hr : Tendsto (fun t : ℝ => z+t•(-e5 i)) (𝓝[>] 0) (𝓝 z) := by
    simpa using (tendsto_const_nhds (x := z)).add (ht.smul (tendsto_const_nhds (x := -e5 i)))
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  obtain ⟨t,ht,hn⟩ := (hp.and (hr.eventually (near z hw hb).eventually_nhds)).exists
  refine no_two_drops hf i j (z := z+t•(-e5 i)) ?_ ?_ ?_
  · intro k
    have ne (l : Fin 5) : 0 ≤ e5 l k := by
      by_cases h : k = l
      · rw [h,e5_same]; norm_num
      · rw [e5_other h]
    simp only [z,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Pi.neg_apply,smul_eq_mul]
    exact add_nonpos (sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg hi.le (ne j)).trans
      (mul_nonneg hj (ne i)))) (mul_nonpos_of_nonneg_of_nonpos ht.le (neg_nonpos.mpr (ne i)))
  · intro k hki hkj
    simp [z,e5_other hki,e5_other hkj]
  · filter_upwards [hn,w.continuous_of_finiteDimensional.continuousAt.eventually
      (eventually_gt_nhds (hpos t ht))] with x hx hx'
    exact hx hx'

open EndPoint in
theorem aligned (hf : Shallow F) (hw : w ≠ 0) (hu : w unit5 = 0) (hb : b unit5 = 0)
    (near : ∀ z : X, w z = 0 → b z < 0 →
      ∀ᶠ x in 𝓝 z, 0 < w x → peak5 x = F x) :
    ∃ r : ℝ, b = r • w := by
  classical
  let S := univ.filter fun i => w (e5 i) < 0
  obtain ⟨j,hj⟩ := pos_exists (w := -w) (neg_ne_zero.mpr hw) (by simp [hu])
  have hs : S.Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _,neg_pos.mp hj⟩⟩
  obtain ⟨i,hi,hmin⟩ := exists_min_image S (fun k => b (e5 k) / w (e5 k)) hs
  have hn := (mem_filter.mp hi).2
  let r := b (e5 i) / w (e5 i)
  have hle (k : Fin 5) : b (e5 k) ≤ r * w (e5 k) := by
    rcases lt_or_ge (w (e5 k)) 0 with hk|hk
    · have hm : r ≤ b (e5 k) / w (e5 k) := hmin k (mem_filter.mpr ⟨mem_univ _,hk⟩)
      exact (le_div_iff_of_neg hk).mp hm
    · have hd := drop_det hf near hn hk
      by_contra! bad
      have hh := mul_lt_mul_of_neg_left bad hn
      have hr : w (e5 i)*r = b (e5 i) := by
        rw [mul_comm]
        exact div_mul_cancel₀ _ hn.ne
      rw [← mul_assoc,hr] at hh
      linarith only [hd,hh]
  have hz : ∑ k, (b (e5 k) - r*w (e5 k)) = 0 := by
    rw [sum_sub_distrib,← mul_sum,weight_sum,weight_sum,hb,hu,mul_zero,sub_zero]
  have he (k : Fin 5) : b (e5 k) = r*w (e5 k) :=
    sub_eq_zero.mp ((sum_eq_zero_iff_of_nonpos
      (fun k _ => sub_nonpos.mpr (hle k))).mp hz k (mem_univ k))
  refine ⟨r,?_⟩
  apply LinearMap.ext
  intro x
  rw [expansion b,LinearMap.smul_apply,smul_eq_mul,expansion w,mul_sum]
  exact sum_congr rfl fun k _ => by rw [he k,mul_left_comm]
end Nonalign

end MaxFive
end
end

/- EqualMainAxis -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.EqPair

private theorem no_axis_pos {F : X → ℝ} {w : Form X} {j : Fin 5}
    (hf : Shallow F) (hw : w ≠ 0) (hu : w unit5 = 0) (hj : w (e5 j) = 0)
    (near : ∀ᶠ y in 𝓝 (-e5 j), 0 < w y → peak5 y = F y) : False := by
  obtain ⟨i,hi⟩ := EndPoint.pos_exists (w := -w) (neg_ne_zero.mpr hw) (by simp [hu])
  obtain ⟨t,ht,hn⟩ := small_step near.eventually_nhds (-e5 i)
  have hp : 0 < w (-e5 j + t • -e5 i) := by
    rw [map_add, map_neg, hj, neg_zero, zero_add, map_smul, smul_eq_mul, map_neg]
    exact mul_pos ht hi
  refine Nonalign.no_two_drops hf i j (z := -e5 j + t • -e5 i) ?_ ?_ ?_
  · intro k
    have he (l : Fin 5) : 0 ≤ e5 l k := by
      by_cases e : k = l
      · rw [e, e5_same]
        exact zero_le_one
      rw [e5_other e]
    exact add_nonpos (neg_nonpos.mpr (he j))
      (mul_nonpos_of_nonneg_of_nonpos ht.le (neg_nonpos.mpr (he i)))
  · intro k hki hkj
    simp [e5_other hki,e5_other hkj]
  · filter_upwards [hn,w.continuous_of_finiteDimensional.continuousAt.eventually
      (eventually_gt_nhds hp)] with y hy hy'
    exact hy hy'

variable {m : Twin} {k l : ℝ} (h : m.EqPair k l)
include h

theorem no_axis {F : X → ℝ} {j : Fin 5} (hf : Shallow F) (hj : m.u.w (e5 j) = 0)
    (near : (∀ᶠ y in 𝓝 (-e5 j), 0 < m.u.w y → peak5 y = F y) ∨
      (∀ᶠ y in 𝓝 (-e5 j), m.u.w y < 0 → peak5 y = F y)) : False := by
  rcases near with hn | hn
  · exact no_axis_pos hf h.ne m.u.w_unit hj hn
  exact no_axis_pos (w := -m.u.w) (j := j) hf (neg_ne_zero.mpr h.ne)
    (by simp [m.u.w_unit]) (by simp [hj]) (by simpa only [LinearMap.neg_apply, neg_pos] using hn)

theorem neg_e_zero {j : Fin 5} (hj : m.u.w (e5 j) = 0) :
    m.u.g (-e5 j) = 0 ∧ m.v.g (-e5 j) = 0 := by
  have hx : m.u.w (-e5 j) = 0 := by rw [map_neg, hj, neg_zero]
  have hp : ¬(0 < m.u.g (-e5 j) ∨ 0 < m.v.g (-e5 j)) :=
    fun h' => h.no_axis m.shS hj (h.pos_side hx h')
  have hn : ¬(m.u.g (-e5 j) < 0 ∨ m.v.g (-e5 j) < 0) :=
    fun h' => h.no_axis m.shAp hj (h.neg_side hx h')
  push Not at hp hn
  exact ⟨le_antisymm hp.1 hn.1, le_antisymm hp.2 hn.2⟩

end MaxFive.Twin.EqPair
end
end

