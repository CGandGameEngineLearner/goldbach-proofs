import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part03Jet
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part13TwoSamples
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part14CaseBoth

/- CaseSeam -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.TwinDup

abbrev Tri := ℝ → ℝ → ℝ → ℝ

def TriEven (J : Tri) := ∀ r x y, J (-r) (-x) (-y) = J r x y
def TriCont (J : Tri) := Continuous (fun p : ℝ × ℝ × ℝ => J p.1 p.2.1 p.2.2)
def mid (p q : Row) (x y : ℝ) := (p.at2 x y + q.at2 x y)/2

def swing (i : Arm) (σ k b a w : ℝ) :=
  i.s * (rel (k + (b-a) + σ*i.s*w/2) - rel (k + a + i.s*w/2))

/-- The two sides of a negative corner. The comparison at the opposite
point uses its positive end when σ = 1 and its negative end when σ = -1. -/
structure Junction (D : Model) (u v : Site) (σ : ℝ) where
  J : Tri
  K : Tri
  C : Bi
  eu : TriEven J
  ev : TriEven K
  cu : TriCont J
  cv : TriCont K
  low : ∀ r x y, D.u.θ*x + D.v.θ*y ≤
    step x (J r x y + mid u.u v.u x y) + step y (K r x y + mid u.v v.v x y)
  full : σ = 1 → ∀ r x y, D.u.θ*x + D.v.θ*y =
    step x (J r x y + mid u.u v.u x y) + step y (K r x y + mid u.v v.v x y)
  rise : ∀ r x y, rel (r + D.L x y) - rel r = C x y +
    swing D.u σ (J r x y) (D.u.b.at2 x y) (mid u.u v.u x y) x +
    swing D.v σ (K r x y) (D.v.b.at2 x y) (mid u.v v.v x y) y

lemma mid_comm (p q : Row) (x y : ℝ) : mid p q x y = mid q p x y := by
  rw [mid,mid,add_comm]

lemma mid_neg (p q : Row) (x y : ℝ) : mid p q (-x) (-y) = -mid p q x y := by
  rw [mid,mid,Row.at2_neg,Row.at2_neg]
  ring

lemma mid_x (p q : Row) : mid p q 1 0 = (p.x+q.x)/2 := by simp [mid]

lemma TriCont.line {J : Tri} (h : TriCont J) (x y : ℝ) :
    Continuous (fun r => J r x y) :=
  (show Continuous (fun p : ℝ × ℝ × ℝ => J p.1 p.2.1 p.2.2) from h).comp
    (continuous_id.prodMk (continuous_const (y := (x,y))))

lemma TriCont.swap {J : Tri} (h : TriCont J) : TriCont (fun r x y => J r y x) :=
  (show Continuous (fun p : ℝ × ℝ × ℝ => J p.1 p.2.1 p.2.2) from h).comp
    (continuous_fst.prodMk (continuous_swap.comp continuous_snd))

namespace Junction
variable {D : Model} {u v : Site} {σ : ℝ} (h : Junction D u v σ)

def symm : Junction D v u σ where
  J := h.J
  K := h.K
  C := h.C
  eu := h.eu
  ev := h.ev
  cu := h.cu
  cv := h.cv
  low r x y := by rw [mid_comm v.u,mid_comm v.v];exact h.low r x y
  full e r x y := by rw [mid_comm v.u,mid_comm v.v];exact h.full e r x y
  rise r x y := by rw [mid_comm v.u,mid_comm v.v];exact h.rise r x y

def swap : Junction D.swap u.swap v.swap σ where
  J r x y := h.K r y x
  K r x y := h.J r y x
  C := sw h.C
  eu r x y := h.ev r y x
  ev r x y := h.eu r y x
  cu := h.cv.swap
  cv := h.cu.swap
  low r x y := by
    simp only [Model.swap,Site.swap,Arm.swap,mid,Row.swap_at2]
    rw [add_comm,add_comm (step _ _)]
    exact h.low r y x
  full e r x y := by
    simp only [Model.swap,Site.swap,Arm.swap,mid,Row.swap_at2]
    rw [add_comm,add_comm (step _ _)]
    exact h.full e r y x
  rise r x y := by
    rw [← D.L_swap]
    simp only [sw,Model.swap,Site.swap,Arm.swap,mid,Row.swap_at2,swing]
    rw [add_right_comm]
    exact h.rise r y x

end Junction

end MaxFive.TwinDup
end
end

/- CaseSeamGerm -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.TwinDup

/-- The common even part of the two directional derivatives at a corner. -/
structure SeamHead (i : PairGate) (z : X) where
  K : X → ℝ
  P : Form X
  Q : Form X
  core : JetCore i.g (ℝ ∙ z) K P
  pair : PairJet i.g z K P Q

namespace SeamHead
variable {i : PairGate} {z : X} (H : SeamHead i z)

theorem exists_head (i : PairGate) (z : X) : Nonempty (SeamHead i z) := by
  obtain ⟨K,P,Q,c,h⟩ := i.sh.jet_pair z
  exact ⟨⟨K,P,Q,c,h.toPairJet⟩⟩

def up (y : X) := H.K y + H.P y + H.Q y
def down (y : X) := H.K y + H.P y - H.Q y

theorem odd (y : X) : 2*H.P y = i.b y + i.delta y := by
  rw [PairGate.b,LinearMap.sub_apply,Gate.b_apply,← H.core.odd]
  ring

private lemma gone {W : Submodule ℝ X} (hz : z ∈ W) (g : ∀ x ∈ W, i.g x = 0)
    {d : X} (hd : d ∈ W) : H.up d = 0 := by
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  obtain ⟨t,ht,e⟩ := (hp.and (H.pair.pos d)).exists
  rw [g _ (W.add_mem hz (W.smul_mem t hd)),g _ hz,zero_add] at e
  exact (mul_eq_zero.mp e.symm).resolve_left ht.ne'

theorem flat {W : Submodule ℝ X} (hz : z ∈ W) (g : ∀ x ∈ W, i.g x = 0)
    {d : X} (hd : d ∈ W) : H.P d = 0 ∧ H.Q d = 0 := by
  have hp := H.core.odd d
  rw [g d hd,g (-d) (W.neg_mem hd)] at hp
  have a := H.gone hz g hd
  have b := H.gone hz g (W.neg_mem hd)
  rw [up] at a b
  rw [H.core.even,map_neg,map_neg] at b
  constructor <;> linarith only [hp,a,b]

/-- Reflection about z removes the even part on an open neighborhood.
Taking the derivative there reads off the exact midpoint of the two
nearby transverse linear parts, without a limit of derivatives. -/
theorem reflect (d : X) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ U V : X → ℝ, Jet i.g (z+e • d) U →
      Jet i.g (z-e • d) V → ∀ y, U y - V (-y) = 2*(H.P y+H.Q y) := by
  have h := i.sh.jet_local_zero H.pair.pos
  have neg : Tendsto (fun x : X => -x) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0 : X))).neg
  have a : ∀ᶠ x in 𝓝 (0 : X), i.g (z+x) - i.g (z-x) = 2*(H.P x + H.Q x) := by
    filter_upwards [h,neg.eventually h] with x hx hy
    rw [sub_eq_add_neg z,hx,hy,H.core.even,map_neg,map_neg]
    ring
  have h0 : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hd : Tendsto (fun e : ℝ => e • d) (𝓝[>] 0) (𝓝 0) := by
    simpa using h0.smul_const d
  filter_upwards [hd.eventually a.eventually_nhds] with e he
  intro U V hu hv y
  have u : Jet (fun x => i.g (z+x)) (e • d) U := by
    intro w
    simpa only [add_assoc] using hu w
  have v : Jet (fun x => i.g (z-x)) (e • d) (fun w => V (-w)) := by
    intro w
    simpa only [sub_eq_add_neg,add_assoc,neg_add,smul_neg] using hv (-w)
  have f : Jet (fun x => 2*(H.P x+H.Q x)) (e • d) (fun w => U w - V (-w)) :=
    (u.sub v).congr he
  exact congrFun (f.unique (((Jet.lin H.P).add (Jet.lin H.Q)).mul 2)) y

end SeamHead
end MaxFive.TwinDup
end
end

/- CaseSeamCompare -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.TwinDup

structure SeamPoint (m : Twin) (z : X) (σ : ℝ) : Prop where
  mem : z ∈ m.oddData.V
  inside : ∃ a b, m.TwoInside a b
  first : 0 < m.T z
  other : (σ = 1 ∧ 0 < m.N z ∧ 0 < m.T (-z)) ∨ (σ = -1 ∧ 0 < m.N (-z))

def SeamHead.jump {i : PairGate} {z : X} (H : SeamHead i z) (σ : ℝ) (y : X) :=
  i.s * (rel (H.down y - (1-σ)*i.delta y/2) - rel (H.up y))

namespace SeamPoint
variable {m : Twin} {z : X} {σ : ℝ} (h : SeamPoint m z σ)
    (U : SeamHead m.u z) (V : SeamHead m.v z)

private lemma pos_eq {A B G : X → ℝ} (t : 0 < m.T z)
    (u : Jet m.u.g z A) (v : Jet m.v.g z B) (g : Jet m.Ap z G)
    (a : m.u.g z = 0) (b : m.v.g z = 0) (y : X) :
    peakJet z y = G y + m.u.s*rel (A y) + m.v.s*rel (B y) := by
  obtain ⟨T,j,_⟩ := m.shT.jet z
  have p : Jet m.p z (fun _ => 0) := j.neg.rel_of_neg (neg_neg_of_pos t)
  have e := Jet.peak5 z
  rw [show peak5 = _ from funext m.plus] at e
  have l := congrFun (e.unique (((g.add ((u.rel_of_zero a).mul m.u.s)).add
    ((v.rel_of_zero b).mul m.v.s)).sub p)) y
  exact l.trans (sub_zero _)

private lemma neg_eq {A B G : X → ℝ} (n : 0 < m.N z)
    (u : Jet m.u.g z A) (v : Jet m.v.g z B) (g : Jet m.Ap z G)
    (a : m.u.g z = 0) (b : m.v.g z = 0) (c : m.u.w z = 0) (d : m.v.w z = 0) (y : X) :
    peakJet z y = G y - m.D y + m.u.s*rel (A y-m.u.delta y) +
      m.v.s*rel (B y-m.v.delta y) := by
  obtain ⟨N,j,_⟩ := m.shN.jet z
  have q : Jet m.q z (fun _ => 0) := j.neg.rel_of_neg (neg_neg_of_pos n)
  have k : Jet m.Am z (fun x => G x - m.D x) := by
    rw [show m.Am = (fun x => m.Ap x - m.D x) from funext fun x => by rw [← m.sub_eq];ring]
    exact g.sub (.lin _)
  have e := Jet.peak5 z
  rw [show peak5 = _ from funext m.minus] at e
  have l := congrFun (e.unique (((k.add (PairGate.jetMinus u a c)).add
    (PairGate.jetMinus v b d)).add q)) y
  exact l.trans (add_zero _)

include h

lemma vanish {x : X} (hx : x ∈ m.oddData.V) :
    m.u.g x = 0 ∧ m.v.g x = 0 ∧ m.u.w x = 0 ∧ m.v.w x = 0 := by
  obtain ⟨a,b,k⟩ := h.inside
  obtain ⟨l,r⟩ := (k.ker_iff x).mp hx
  obtain ⟨p,q,_⟩ := k.vanish x l r
  exact ⟨p,q,l,r⟩

lemma vanish_D {x : X} (hx : x ∈ m.oddData.V) : m.D x = 0 := by
  obtain ⟨_,_,l,r⟩ := h.vanish hx
  obtain ⟨u,v⟩ := (m.oddData.mem_V x).mp hx
  obtain ⟨p,q⟩ := m.kernel_zero x u v
  have e := m.balance x
  rw [p,q,m.u.gap_zero x l,m.v.gap_zero x r] at e
  linarith only [e]

theorem balance (y : X) :
    0 ≤ m.D y + m.u.step y (U.up y) + m.v.step y (V.up y) ∧
    (σ = 1 → 0 = m.D y + m.u.step y (U.up y) + m.v.step y (V.up y)) := by
  obtain ⟨a,b,c,d⟩ := h.vanish h.mem
  have j : Jet (fun x => m.p x + m.q x) z
      (fun x => m.D x + m.u.step x (U.up x) + m.v.step x (V.up x)) := by
    rw [funext m.balance]
    exact ((Jet.lin m.D).add (PairGate.jetGap U.pair.pos a c)).add
      (PairGate.jetGap V.pair.pos b d)
  obtain ⟨u,v⟩ := (m.oddData.mem_V z).mp h.mem
  obtain ⟨p,q⟩ := m.kernel_zero z u v
  refine ⟨(Jet.const 0).le_of_local j (by rw [p,q,zero_add])
      (Eventually.of_forall fun x => add_nonneg (m.p_nonneg x) (m.q_nonneg x)) y,?_⟩
  intro hs
  have n : 0 < m.N z := by
    rcases h.other with e|e
    · exact e.2.1
    exact False.elim (by linarith only [e.1,hs])
  obtain ⟨_,jt,_⟩ := m.shT.jet z
  obtain ⟨_,jn,_⟩ := m.shN.jet z
  have pt : Jet m.p z (fun _ => 0) := jt.neg.rel_of_neg (neg_neg_of_pos h.first)
  have pn : Jet m.q z (fun _ => 0) := jn.neg.rel_of_neg (neg_neg_of_pos n)
  have e := congrFun ((pt.add pn).unique j) y
  simpa only [zero_add] using e

theorem cross : ∃ L : Form X, ∀ y,
    peakJet (-z) y - peakJet z y = L y + U.jump σ y + V.jump σ y := by
  obtain ⟨a,b,_,_⟩ := h.vanish h.mem
  obtain ⟨c,d,e,f⟩ := h.vanish (m.oddData.V.neg_mem h.mem)
  obtain ⟨G,g,_⟩ := m.shAp.jet z
  obtain ⟨H,k,_⟩ := m.shAp.jet (-z)
  obtain ⟨L,l⟩ := m.shAp.jet_sub k (show Jet m.Ap (- -z) G by rwa [neg_neg])
  have p (y : X) : peakJet z y = G y + m.u.s*rel (U.up y) + m.v.s*rel (V.up y) :=
    pos_eq h.first U.pair.pos V.pair.pos g a b y
  rcases h.other with ⟨s,_,t⟩|⟨s,n⟩
  · refine ⟨L,fun y => ?_⟩
    have q : peakJet (-z) y = H y + m.u.s*rel (U.down y) + m.v.s*rel (V.down y) :=
      pos_eq t U.pair.neg V.pair.neg k c d y
    rw [p,q,s,SeamHead.jump,SeamHead.jump,← l]
    simp only [sub_self,zero_mul,zero_div,sub_zero]
    ring
  refine ⟨L-m.D,fun y => ?_⟩
  have q : peakJet (-z) y = H y - m.D y + m.u.s*rel (U.down y-m.u.delta y) +
      m.v.s*rel (V.down y-m.v.delta y) := neg_eq n U.pair.neg V.pair.neg k c d e f y
  rw [p,q,s,SeamHead.jump,SeamHead.jump,LinearMap.sub_apply,← l,
    show (1- -1)*m.u.delta y/2=m.u.delta y by ring,
    show (1- -1)*m.v.delta y/2=m.v.delta y by ring]
  ring

end SeamPoint
end MaxFive.TwinDup
end
end

/- CaseSeamAlign -/
section
noncomputable section
namespace MaxFive.TwinDup.SeamHead

variable {i : PairGate} {z : X} (H : SeamHead i z)

lemma jump_zero (σ : ℝ) {d : X} (hd : i.w d = 0) (hp : H.P d = 0 ∧ H.Q d = 0) :
    H.jump σ d = 0 := by
  simp [jump,up,down,hp.1,hp.2,i.w_zero d hd]

lemma midpoint {p q : Row} {v : X} {x y k : ℝ} {U V : X → ℝ}
    (e : U v - V (-v) = 2*(H.P v + H.Q v))
    (u : U v = k + p.at2 x y + i.delta v/2)
    (w : V (-v) = k - q.at2 x y - i.delta v/2) :
    H.P v + H.Q v = mid p q x y + i.delta v/2 := by
  rw [mid]
  linarith only [e,u,w]

private lemma step_normal {w k s : ℝ} (hs : s = 1 ∨ s = -1) :
    s * rel (k + s*w/2) - s * rel (k + s*w/2 - s*w) = step w k := by
  rw [step]
  rcases hs with e|e
  · rw [e,one_mul,one_mul,one_mul,show k+w/2-w=k-w/2 by ring]
  rw [e,neg_one_mul,neg_one_mul,neg_one_mul,
    show k + -w/2 - -w = k+w/2 by ring,
    show k + -w/2 = k-w/2 by ring]
  ring

theorem align {B : Arm} {p q : Row} {d v : X} (σ r x y w : ℝ)
    (s : B.s = i.s) (hd : i.w d = 0) (hp : H.P d = 0 ∧ H.Q d = 0)
    (hw : i.w v = w) (hb : i.b v = B.b.at2 x y)
    (a : H.P v + H.Q v = mid p q x y + i.delta v/2) :
    i.step (r • d + v) (H.up (r • d + v)) =
      step w (H.K (r • d + v) + mid p q x y) ∧
    H.jump σ (r • d + v) =
      swing B σ (H.K (r • d + v)) (B.b.at2 x y) (mid p q x y) w := by
  have e : i.delta v = B.s*w := by
    rw [s,← hw,i.w_apply]
    rcases i.sign with h|h <;> rw [h] <;> ring
  have e' : i.delta (r • d + v) = B.s*w := by
    rw [map_add,map_smul,i.w_zero d hd,smul_zero,zero_add,e]
  have b : H.P v - H.Q v = B.b.at2 x y - mid p q x y + B.s*w/2 := by
    linarith only [a,e,H.odd v,hb]
  have u : H.up (r • d + v) = H.K (r • d + v) + mid p q x y + B.s*w/2 := by
    rw [up,map_add,map_add,map_smul,map_smul,hp.1,hp.2,smul_zero,zero_add,
      zero_add,add_assoc,a,e,add_assoc]
  have j : H.down (r • d + v) - (1-σ)*i.delta (r • d + v)/2 =
      H.K (r • d + v) + (B.b.at2 x y-mid p q x y) + σ*B.s*w/2 := by
    rw [down,map_add,map_add,map_smul,map_smul,hp.1,hp.2,smul_zero,zero_add,
      zero_add,add_sub_assoc,b,e']
    ring
  constructor
  · rw [PairGate.step,u,e',← s]
    exact step_normal B.sign
  rw [jump,swing,u,j,← s]

end MaxFive.TwinDup.SeamHead
end
end

/- CaseSeamPlane -/
section
noncomputable section
namespace MaxFive.TwinDup.Frame

variable {m : Twin} {C : Chart m.oddData} (A : Frame C) {t : ℝ}

def spoke (r x y : ℝ) := r • C.S + A.vec x y

lemma spoke_eq (r x y : ℝ) :
    A.spoke r x y = C.y r 0 (A.D.X.at2 x y) (A.D.Z.at2 x y) := by
  simp only [spoke,A.vec_eq,C.y_expand A.ha,zero_smul,zero_add,add_zero,add_assoc]

lemma spoke_axis : A.spoke 1 0 0 = C.S := by
  simp [spoke,A.vec_eq,Row.at2,C.y_zero]

lemma spoke_neg (r x y : ℝ) : A.spoke (-r) (-x) (-y) = -A.spoke r x y := by
  rw [A.spoke_eq,A.spoke_eq,C.y_neg,neg_zero,Row.at2_neg,Row.at2_neg]

lemma spoke_cont : Continuous (fun p : ℝ × ℝ × ℝ => A.spoke p.1 p.2.1 p.2.2) := by
  simp only [A.spoke_eq,C.y_expand A.ha,Row.at2]
  fun_prop

private lemma side_zero {s : ℝ} (ht : |t| = 1) (r x y : ℝ)
    (e : fullPeak (C.y s t 0 0) = 1) : 0 ≤ peakJet (C.y s t 0 0) (C.y r 0 x y) := by
  rcases le_total 0 t with l|l
  · rw [abs_of_nonneg l] at ht
    have a : C.y s t 0 0 (C.π 2) = fullPeak (C.y s t 0 0) := by rw [C.y2,e,ht]
    simpa only [C.y2] using peakJet_ge a (C.y r 0 x y)
  rw [abs_of_nonpos l] at ht
  have a : C.y s t 0 0 (C.π 3) = fullPeak (C.y s t 0 0) := by rw [C.y3,e,ht]
  simpa only [C.y3,neg_zero] using peakJet_ge a (C.y r 0 x y)

private lemma left_peak (C : Chart m.oddData) (ht : |t| = 1) (r x y : ℝ) :
    peakJet (C.y (-1) t 0 0) (C.y r 0 x y) = rel (-r) := by
  have e : fullPeak (C.y (-1) t 0 0) = 1 := by
    change peak5 _ = 1
    rw [C.peak_y,ht]
    norm_num
  apply le_antisymm
  · apply peakJet_le
    intro i hi
    rw [e] at hi
    obtain ⟨j,rfl⟩ := C.π.surjective i
    fin_cases j <;> norm_num [Chart.y,Chart.raw] at hi <;> norm_num [Chart.y,Chart.raw] <;>
      first | exact le_rel _ | exact rel_nonneg _
  have a : C.y (-1) t 0 0 (C.π 1) = fullPeak (C.y (-1) t 0 0) := by
    rw [C.y1,e,neg_neg]
  exact max_le (side_zero ht r x y e) (by simpa only [C.y1] using peakJet_ge a (C.y r 0 x y))

private lemma right_peak (C : Chart m.oddData) (ht : |t| = 1) (r x y : ℝ) :
    peakJet (C.y 1 t 0 0) (C.y r 0 x y) = rel (r+2*max x y) := by
  have e : fullPeak (C.y 1 t 0 0) = 1 := by
    change peak5 _ = 1
    rw [C.peak_y,ht]
    norm_num
  rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2),← max_add_add_left]
  apply le_antisymm
  · apply peakJet_le
    intro i hi
    rw [e] at hi
    obtain ⟨j,rfl⟩ := C.π.surjective i
    fin_cases j <;> norm_num [Chart.y,Chart.raw] at hi <;> norm_num [Chart.y,Chart.raw]
    · exact (le_max_left _ _).trans (le_rel _)
    · exact rel_nonneg _
    · exact rel_nonneg _
    · exact (le_max_right _ _).trans (le_rel _)
  have a : C.y 1 t 0 0 (C.π 0) = fullPeak (C.y 1 t 0 0) := by simp [C.y0,e]
  have b : C.y 1 t 0 0 (C.π 4) = fullPeak (C.y 1 t 0 0) := by simp [C.y4,e]
  refine max_le (side_zero ht r x y e) (max_le ?_ ?_)
  · simpa only [C.y0] using peakJet_ge a (C.y r 0 x y)
  simpa only [C.y4] using peakJet_ge b (C.y r 0 x y)

lemma geom (ht : |t| = 1) (r x y : ℝ) :
    peakJet (-C.y (-1) t 0 0) (A.spoke r x y) -
      peakJet (C.y (-1) t 0 0) (A.spoke r x y) = r + (rel (r+A.D.L x y)-rel r) := by
  rw [A.spoke_eq,C.y_neg,neg_neg,neg_zero,left_peak C ht,
    right_peak C (by rw [abs_neg,ht] : |-t|=1),Model.L]
  linarith only [rel_sub_neg r]

end MaxFive.TwinDup.Frame
end
end

/- CaseSeamBuild -/
section
noncomputable section
namespace MaxFive.TwinDup.Frame

variable {m : Twin} {C : Chart m.oddData} (A : Frame C) {t σ : ℝ}
    (ht : |t| = 1) (h : SeamPoint m (C.y (-1) t 0 0) σ)
    (U : SeamHead m.u (C.y (-1) t 0 0)) (V : SeamHead m.v (C.y (-1) t 0 0))

lemma in_axis : C.S ∈ m.oddData.V := C.x_kernel 0 1 0

include h

private lemma u_flat : U.P C.S = 0 ∧ U.Q C.S = 0 :=
  U.flat h.mem (fun _ hx => (h.vanish hx).1) (in_axis (C := C))

private lemma v_flat : V.P C.S = 0 ∧ V.Q C.S = 0 :=
  V.flat h.mem (fun _ hx => (h.vanish hx).2.1) (in_axis (C := C))

private lemma value (r x y : ℝ) :
    m.D (A.spoke r x y) = -A.D.u.θ*x-A.D.v.θ*y := by
  rw [spoke,map_add,map_smul,h.vanish_D (in_axis (C := C)),smul_zero,zero_add,A.d]

include ht

include A in
private lemma junction_slope {L : Form X}
    (e : ∀ y, peakJet (-C.y (-1) t 0 0) y - peakJet (C.y (-1) t 0 0) y =
      L y + U.jump σ y + V.jump σ y) :
    L C.S = 1 := by
  obtain ⟨_,_,a,b⟩ := h.vanish (in_axis (C := C))
  have k := A.geom ht 1 0 0
  rw [A.spoke_axis,e,U.jump_zero σ a (u_flat h U),V.jump_zero σ b (v_flat h V)] at k
  simpa [Model.L,Row.at2] using k

theorem assemble {u v : Site}
    (au : ∀ x y, U.P (A.vec x y) + U.Q (A.vec x y) =
      mid u.u v.u x y + m.u.delta (A.vec x y)/2)
    (av : ∀ x y, V.P (A.vec x y) + V.Q (A.vec x y) =
      mid u.v v.v x y + m.v.delta (A.vec x y)/2) :
    Nonempty (Junction A.D u v σ) := by
  obtain ⟨_,_,a,b⟩ := h.vanish (in_axis (C := C))
  have l (r x y : ℝ) := U.align σ r x y x A.su a (u_flat h U)
    (A.wu x y) (A.bu x y) (au x y)
  have k (r x y : ℝ) := V.align σ r x y y A.sv b (v_flat h V)
    (A.wv x y) (A.bv x y) (av x y)
  have bal (r x y : ℝ) := h.balance U V (A.spoke r x y)
  obtain ⟨L,e⟩ := h.cross U V
  have sl := junction_slope A ht h U V e
  refine ⟨{
    J := fun r x y => U.K (A.spoke r x y)
    K := fun r x y => V.K (A.spoke r x y)
    C := fun x y => L (A.vec x y)
    eu := fun r x y => by simp only [A.spoke_neg,U.core.even]
    ev := fun r x y => by simp only [A.spoke_neg,V.core.even]
    cu := U.core.shallow.cont.comp A.spoke_cont
    cv := V.core.shallow.cont.comp A.spoke_cont
    low := ?_
    full := ?_
    rise := ?_
  }⟩
  · intro r x y
    have p := (bal r x y).1
    rw [value A h,spoke,(l r x y).1,(k r x y).1] at p
    unfold spoke
    linarith only [p]
  · intro s r x y
    have p := (bal r x y).2 s
    rw [value A h,spoke,(l r x y).1,(k r x y).1] at p
    unfold spoke
    linarith only [p]
  intro r x y
  have f := A.geom ht r x y
  rw [e,spoke,map_add,map_smul,sl,smul_eq_mul,mul_one,(l r x y).2,(k r x y).2] at f
  unfold spoke
  linarith only [f]

end MaxFive.TwinDup.Frame
end
end

/- CaseSeamFrame -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.TwinDup.Frame

variable {m : Twin} {C : Chart m.oddData} (A : Frame C)

private lemma opposite (x y : ℝ) : -A.vec x y = A.vec (-x) (-y) := by
  rw [A.vec_eq,A.vec_eq,C.y_neg,neg_zero,Row.at2_neg,Row.at2_neg]

private lemma nearby {t : ℝ} (ht : |t| = 1) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, A.F.Good (C.y (-1+e) t 0 0) ∧
      A.F.Good (C.y (-1-e) t 0 0) := by
  have l := A.good_near (-1) t (by intro h;rw [h,abs_zero] at ht;exact zero_ne_one ht)
  have h : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have p : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := eventually_mem_nhdsWithin
  have a : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h,p.mono fun _ k => k.ne'⟩
  have b : Tendsto (fun e : ℝ => -e) (𝓝[>] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using h.neg,p.mono fun _ k => (neg_lt_zero.mpr k).ne⟩
  exact (a.eventually l).and (b.eventually l)

theorem junction {a b : ℝ} (hi : m.TwoInside a b) {t σ : ℝ} (ht : |t| = 1)
    (hz : 0 < (A.site (-1) t).T)
    (he : (σ=1 ∧ 0 < (A.site (-1) t).N ∧ 0 < (A.site 1 (-t)).T) ∨
      (σ = -1 ∧ 0 < (A.site 1 (-t)).N)) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, Nonempty (Junction A.D (A.site (-1+e) t) (A.site (-1-e) t) σ) := by
  have h : SeamPoint m (C.y (-1) t 0 0) σ := by
    refine ⟨(C.y_mem A.ha _ _ _ _).mpr ⟨rfl,rfl⟩,⟨a,b,hi⟩,by rwa [A.specT] at hz,?_⟩
    rw [C.y_neg,neg_neg,neg_zero]
    simpa only [A.specN,A.specT] using he
  obtain ⟨U⟩ := SeamHead.exists_head m.u (C.y (-1) t 0 0)
  obtain ⟨V⟩ := SeamHead.exists_head m.v (C.y (-1) t 0 0)
  filter_upwards [A.nearby ht,U.reflect C.S,V.reflect C.S] with e g hu hv
  have plus : C.y (-1) t 0 0 + e • C.S = C.y (-1+e) t 0 0 := by
    rw [C.y_center A.ha,C.y_center A.ha,C.x_expand,C.x_expand,add_smul]
    simp
    abel
  have minus : C.y (-1) t 0 0 - e • C.S = C.y (-1-e) t 0 0 := by
    rw [C.y_center A.ha,C.y_center A.ha,C.x_expand,C.x_expand,sub_smul]
    simp
    abel
  rw [plus,minus] at hu hv
  apply A.assemble ht h U V
  · intro x y
    refine U.midpoint (hu _ _ (A.F.u.jet g.1.u) (A.F.u.jet g.2.u) (A.vec x y))
      (A.siteU _ _ x y) ?_
    rw [A.opposite,A.siteU,A.D.u.even,Row.at2_neg,← A.opposite,map_neg]
    ring
  intro x y
  refine V.midpoint (hv _ _ (A.F.v.jet g.1.v) (A.F.v.jet g.2.v) (A.vec x y))
    (A.siteV _ _ x y) ?_
  rw [A.opposite,A.siteV,A.D.v.even,Row.at2_neg,← A.opposite,map_neg]
  ring

end MaxFive.TwinDup.Frame
end
end

/- CaseSeamAxis -/
section
noncomputable section
namespace MaxFive.TwinDup.Junction

variable {D : Model} {u v : Site} {σ : ℝ} (h : Junction D u v σ)

lemma axis (r : ℝ) : |h.J r 1 0 - (D.u.θ-1/2)| ≤ (u.u.x+v.u.x)/2 := by
  have a := h.low r 1 0
  have b := h.low (-r) (-1) (-0)
  rw [h.eu,mid_neg,mid_x] at b
  rw [mid_x] at a
  simp only [step_eq,abs_neg,abs_one,div_one,one_mul,mul_one,neg_zero,mul_zero,
    zero_mul,add_zero,mul_neg,neg_one_mul] at a b
  have l : D.u.θ ≤ 1/2 + (h.J r 1 0 + (u.u.x+v.u.x)/2) := by
    rw [clip] at a
    exact (le_min_iff.mp ((le_max_iff.mp a).resolve_left D.u.lo.not_ge)).2
  have k : 1/2 + (h.J r 1 0 + -((u.u.x+v.u.x)/2)) ≤ D.u.θ := by
    have e := neg_le_neg_iff.mp b
    rw [clip] at e
    exact (min_le_iff.mp (max_le_iff.mp e).2).resolve_left D.u.hi.not_ge
  rw [abs_le]
  constructor <;> linarith only [l,k]

lemma fixed (e : u.u.x + v.u.x = 0) (r : ℝ) : h.J r 1 0 = D.u.θ-1/2 := by
  have a := h.axis r
  rw [e,zero_div] at a
  exact sub_eq_zero.mp (abs_nonpos_iff.mp a)

end MaxFive.TwinDup.Junction
end
end

/- CaseCornerOrder -/
section
noncomputable section
namespace MaxFive.TwinDup.Corner

def diff (k a b : ℝ) := rel (k+a) - rel (k+b)

def change (i : Arm) (k b x : ℝ) := i.s * diff k (b+i.s*x/2) (i.s*x/2)

lemma change_step (i : Arm) (k b x : ℝ) :
    change i k b x + step x k = i.s * diff k (b+i.s*x/2) (-(i.s*x/2)) := by
  unfold change diff step
  rcases i.sign with e|e <;>
    simp only [e,one_mul,neg_one_mul,neg_div,neg_neg,← sub_eq_add_neg] <;> ring

lemma rel_ord {u v : ℝ} (h : u ≤ v) : rel u ≤ rel v := max_le_max le_rfl h

lemma rel_lip {u v : ℝ} (h : u ≤ v) : rel v - rel u ≤ v - u := by
  linarith only [rel_sub_neg v,rel_sub_neg u,rel_ord (neg_le_neg h)]

lemma diff_mono {k l a b : ℝ} (h : k ≤ l) (hab : b ≤ a) : diff k a b ≤ diff l a b := by
  unfold diff
  rcases le_total (k+b) 0 with e|e
  · rw [rel_of_nonpos e,sub_zero]
    rcases le_total (l+b) 0 with f|f
    · rw [rel_of_nonpos f,sub_zero]
      exact rel_ord (by linarith only [h])
    rw [rel_of_nonneg f]
    exact max_le (by linarith only [le_rel (l+a),hab]) (by linarith only [le_rel (l+a),e])
  rw [rel_of_nonneg e,rel_of_nonneg (by linarith only [e,hab] : 0 ≤ k+a),
    rel_of_nonneg (by linarith only [e,h] : 0 ≤ l+b)]
  linarith only [le_rel (l+a)]

lemma diff_anti {k l a b : ℝ} (h : l ≤ k) (hab : a ≤ b) : diff k a b ≤ diff l a b := by
  have q := diff_mono h hab
  unfold diff at *
  linarith only [q]

lemma one_side {k l p : ℝ} (hk : |k| ≤ 1/2) (hl : |l| ≤ 1/2)
    (hp : p=1/2 ∨ p= -(1/2)) (a : ℝ) :
    diff k a p ≤ diff l a p ∨ diff k a (-p) ≤ diff l a (-p) := by
  have h : diff k a (1/2) ≤ diff l a (1/2) ∨ diff k a (-(1/2)) ≤ diff l a (-(1/2)) := by
    obtain ⟨bk,ck⟩ := abs_le.mp hk
    obtain ⟨bl,cl⟩ := abs_le.mp hl
    rcases le_total k l with e|e
    · right
      rw [diff,diff,rel_of_nonpos (by linarith only [ck] : k+ -(1/2) ≤ 0),
        rel_of_nonpos (by linarith only [cl] : l+ -(1/2) ≤ 0)]
      rw [sub_zero,sub_zero]
      exact rel_ord (by linarith only [e])
    left
    rw [diff,diff,rel_of_nonneg (by linarith only [bk] : 0 ≤ k+1/2),
      rel_of_nonneg (by linarith only [bl] : 0 ≤ l+1/2)]
    linarith only [rel_lip (show l+a ≤ k+a by linarith only [e])]
  rcases hp with rfl|rfl
  · exact h
  rw [neg_neg]
  exact h.symm

lemma arm_or {k l x : ℝ} (hk : |k| ≤ 1/2) (hl : |l| ≤ 1/2)
    (hx : x=1 ∨ x= -1) (i : Arm) (b : ℝ) :
    change i k b x ≤ change i l b x ∨
    change i k b x + step x k ≤ change i l b x + step x l := by
  have h : i.s*x/2=1/2 ∨ i.s*x/2= -(1/2) := by
    rcases i.sign with e|e <;> rcases hx with rfl|rfl <;> norm_num [e]
  rw [change_step,change_step]
  unfold change
  rcases i.sign with e|e
  · simp only [e,one_mul]
    simpa only [e,one_mul] using one_side hk hl h (b+i.s*x/2)
  simp only [e,neg_one_mul,neg_le_neg_iff]
  simpa only [e,neg_one_mul,neg_le_neg_iff] using one_side hl hk h (b+i.s*x/2)

def Both (i : Arm) (k l b x : ℝ) :=
  change i k b x ≤ change i l b x ∧
  change i k b x + step x k ≤ change i l b x + step x l

lemma both_one {k l b y : ℝ} (i : Arm) (e : i.s=1) (h : k ≤ l) (hb : |y| ≤ b) :
    Both i k l b y ∧ Both i l k (-b) (-y) := by
  obtain ⟨a,c⟩ := abs_le.mp hb
  simp only [Both,change_step]
  simp only [change,e,one_mul]
  constructor
  · constructor <;> exact diff_mono h (by linarith only [a,c])
  constructor <;> exact diff_anti h (by linarith only [a,c])

lemma both_neg {k l b y : ℝ} (i : Arm) (e : i.s= -1) (h : l ≤ k) (hb : |y| ≤ b) :
    Both i k l b y ∧ Both i l k (-b) (-y) := by
  obtain ⟨a,c⟩ := abs_le.mp hb
  simp only [Both,change_step]
  simp only [change,e,neg_one_mul,neg_le_neg_iff]
  constructor
  · constructor <;> exact diff_mono h (by linarith only [a,c])
  constructor <;> exact diff_anti h (by linarith only [a,c])

lemma both_pos_or {b y : ℝ} (i : Arm) (k l : ℝ) (hb : |y| ≤ b) :
    Both i k l b y ∨ Both i k l (-b) (-y) := by
  rcases i.sign with e|e
  · rcases le_total k l with h|h
    · exact .inl (both_one i e h hb).1
    exact .inr (both_one i e h hb).2
  rcases le_total l k with h|h
  · exact .inl (both_neg i e h hb).1
  exact .inr (both_neg i e h hb).2

lemma both_or {b y : ℝ} (i : Arm) (k l : ℝ) (hb : |y| ≤ |b|) :
    Both i k l b y ∨ Both i k l (-b) (-y) := by
  rcases le_total 0 b with h|h
  · rw [abs_of_nonneg h] at hb
    exact both_pos_or i k l hb
  rw [abs_of_nonpos h,← abs_neg y] at hb
  simpa only [neg_neg] using (both_pos_or i k l hb).symm

end MaxFive.TwinDup.Corner
end
end

/- CaseCornerLocal -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.TwinDup.Corner

structure Center (D : Model) (u v : Site) : Prop where
  first : ∀ x y, mid u.u v.u x y = 0
  second : ∀ x y, mid u.v v.v x y = 0
  bx : 0 ≤ D.u.b.x
  byy : 0 ≤ D.v.b.y

variable {D : Model} {u v : Site}

theorem Center.swap (m : Center D u v) : Center D.swap u.swap v.swap := by
  refine ⟨fun x y => ?_,fun x y => ?_,m.byy,m.bx⟩
  · simp only [Site.swap,mid,Row.swap_at2]
    exact m.second y x
  simp only [Site.swap,mid,Row.swap_at2]
  exact m.first y x

def shift (t p : ℝ) := rel (t+p) - rel t

lemma drop_neg {p : ℝ} (e : shift 0 p ≤ shift 1 p) : 0 ≤ p := by
  by_contra! a
  rw [shift,shift,zero_add,rel_of_nonpos a.le,rel_of_nonneg le_rfl,
    rel_of_nonneg zero_le_one] at e
  have h : rel (1+p) < 1 := max_lt zero_lt_one (by linarith only [a])
  linarith only [e,h]

lemma drop_pos {p : ℝ} (e : shift 0 p ≤ shift (-1) p) : p ≤ 0 := by
  by_contra! a
  rw [shift,shift,zero_add,rel_of_nonneg a.le,rel_of_nonneg le_rfl,
    rel_of_nonpos (neg_nonpos.mpr zero_le_one)] at e
  have h : rel (-1+p) < p := max_lt a (by linarith only [a])
  linarith only [e,h]

variable (m : Center D u v) (h : Junction D u v 1)
include m h

lemma center_full (r x y : ℝ) :
    D.u.θ*x + D.v.θ*y = step x (h.J r x y) + step y (h.K r x y) := by
  simpa only [m.first,m.second,add_zero] using h.full rfl r x y

lemma center_rise (r x y : ℝ) :
    shift r (D.L x y) = h.C x y + change D.u (h.J r x y) (D.u.b.at2 x y) x +
      change D.v (h.K r x y) (D.v.b.at2 x y) y := by
  simpa only [m.first,m.second,swing,one_mul,add_zero,sub_zero,add_assoc,change,diff,shift]
    using h.rise r x y

/-- The second term varies by at most the absolute size of the transverse
coordinate. The first term is therefore strictly inside the clipping range. -/
lemma center_inner {y : ℝ} (hy : |y| < D.u.θ) (ht : |y| < 1-D.u.θ) (r : ℝ) :
    |h.J r 1 y - (D.u.θ-1/2)| ≤ |y| := by
  have e := center_full m h r 1 y
  rw [step_eq,step_eq,mul_one,abs_one,div_one,one_mul] at e
  have hδ : |y*(D.v.θ - clip (h.K r 1 y / |y|))| ≤ |y| := by
    rw [abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ?_)
    constructor <;> linarith only [clip_nonneg (h.K r 1 y / |y|),
      clip_le (h.K r 1 y / |y|),D.v.lo,D.v.hi]
  rw [mul_sub,mul_comm y D.v.θ,show D.v.θ*y-y*clip (h.K r 1 y / |y|) =
    clip (h.J r 1 y) - D.u.θ by linarith only [e]] at hδ
  obtain ⟨l,g⟩ := abs_le.mp hδ
  have low : -(1/2) < h.J r 1 y := by
    by_contra! k
    rw [clip_bot (show h.J r 1 y ≤ -1/2 by linarith only [k])] at l
    linarith only [l,hy]
  have high : h.J r 1 y < 1/2 := by
    by_contra! k
    rw [clip_top k] at g
    linarith only [g,ht]
  rw [clip_mid (abs_le.mpr ⟨low.le,high.le⟩),
    show 1/2 + h.J r 1 y - D.u.θ = h.J r 1 y - (D.u.θ-1/2) by ring] at hδ
  exact hδ

lemma center_bound {y : ℝ} (hy : |y| < D.u.θ) (ht : |y| < 1-D.u.θ) (r : ℝ) :
    |h.J r 1 y| ≤ 1/2 := by
  obtain ⟨l,g⟩ := abs_le.mp (center_inner m h hy ht r)
  rw [abs_le]
  constructor <;> linarith only [l,g,hy,ht]

lemma center_order {r t x y : ℝ} (hx : x=1 ∨ x= -1)
    (hr : |h.J r x y| ≤ 1/2) (ht : |h.J t x y| ≤ 1/2)
    (e : Both D.v (h.K r x y) (h.K t x y) (D.v.b.at2 x y) y) :
    shift r (D.L x y) ≤ shift t (D.L x y) := by
  rw [center_rise m h,center_rise m h]
  rcases arm_or hr ht hx D.u (D.u.b.at2 x y) with a|a
  · exact add_le_add (add_le_add le_rfl a) e.1
  linarith only [center_full m h r x y,center_full m h t x y,a,e.2]

lemma center_pair {y : ℝ} (hy : |y| < D.u.θ) (ht : |y| < 1-D.u.θ)
    (hb : |y| ≤ |D.v.b.at2 1 y|) (r t : ℝ) :
    shift r (D.L 1 y) ≤ shift t (D.L 1 y) ∨
      shift (-r) (D.L (-1) (-y)) ≤ shift (-t) (D.L (-1) (-y)) := by
  have f := center_bound m h hy ht
  rcases both_or D.v (h.K r 1 y) (h.K t 1 y) hb with e|e
  · exact .inl (center_order m h (.inl rfl) (f r) (f t) e)
  right
  apply center_order m h (.inr rfl)
  · rw [h.eu];exact f r
  · rw [h.eu];exact f t
  rw [h.ev,h.ev,Row.at2_neg]
  exact e

end MaxFive.TwinDup.Corner
end
end

/- CaseCornerEdge -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.TwinDup.Corner

lemma row_boundary {p : Row} (hp : p.x ≤ 0) (he : ∀ᶠ y : ℝ in 𝓝 0, 0 ≤ p.at2 1 y) :
    p.x=0 ∧ p.y=0 := by
  have f : p.x=0 := le_antisymm hp (by simpa using he.self_of_nhds)
  have hn : Tendsto (fun y : ℝ => -y) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).neg
  have ne : ∀ᶠ y : ℝ in 𝓝[≠] 0, y ≠ 0 := eventually_mem_nhdsWithin
  obtain ⟨y,h,hy,hny⟩ := (ne.and ((he.and (hn.eventually he)).filter_mono nhdsWithin_le_nhds)).exists
  simp only [Row.at2,f,mul_one,zero_add,mul_neg] at hy hny
  exact ⟨f,(mul_eq_zero.mp (le_antisymm (neg_nonneg.mp hny) hy)).resolve_right h⟩

lemma edge {p q : Row} (e : p.det q ≠ 0)
    (h : ∀ᶠ y : ℝ in 𝓝 0, 0 ≤ max (p.at2 1 y) (q.at2 1 y)) : 0 < max p.x q.x := by
  by_contra! bad
  obtain ⟨hp,hq⟩ := max_le_iff.mp bad
  have f (a : Row) (ha : a.x < 0) : ∀ᶠ y : ℝ in 𝓝 0, a.at2 1 y < 0 := by
    have c : Continuous (fun y : ℝ => a.at2 1 y) := by unfold Row.at2;fun_prop
    exact c.continuousAt.eventually_lt_const (by simpa using ha)
  apply e
  rw [Row.det]
  rcases hp.eq_or_lt with r|r
  · rcases hq.eq_or_lt with t|t
    · simp [r,t]
    obtain ⟨a,b⟩ := row_boundary hp (by
      filter_upwards [h,f q t] with y s n
      exact (le_max_iff.mp s).resolve_right n.not_ge)
    simp [a,b]
  obtain ⟨a,b⟩ := row_boundary hq (by
    filter_upwards [h,f p r] with y s n
    exact (le_max_iff.mp s).resolve_left n.not_ge)
  simp [a,b]

variable {D : Model} {u v : Site} (m : Center D u v) (h : Junction D u v 1)
include m h

lemma other_nonzero : D.v.b.x ≠ 0 := by
  intro e
  have f := center_bound m h (y := 0) (by simpa using D.u.lo)
    (by simpa using sub_pos.mpr D.u.hi)
  have g : ∀ r : ℝ, |h.J r (-1) 0| ≤ 1/2 := by
    intro r
    simpa only [neg_neg,neg_zero] using
      (show |h.J (-(-r)) (-1) (-0)| ≤ 1/2 by rw [h.eu];exact f (-r))
  have a (x : ℝ) (hx : x=1 ∨ x= -1) (s : ∀ r, |h.J r x 0| ≤ 1/2) : D.L x 0=0 := by
    have d (t : ℝ) : shift 0 (D.L x 0) ≤ shift t (D.L x 0) := by
      apply center_order m h hx (s 0) (s t)
      simp [Both,change,diff,step,Row.at2,e]
    exact le_antisymm (drop_pos (d (-1))) (drop_neg (d 1))
  have hp := a 1 (.inl rfl) f
  have hn := a (-1) (.inr rfl) g
  simp only [Model.L,Row.at2,mul_one,mul_zero,add_zero,mul_neg] at hp hn
  have tx : D.X.x=0 := by
    linarith only [hp,hn,le_max_left D.X.x D.Z.x,le_max_left (-D.X.x) (-D.Z.x)]
  have tz : D.Z.x=0 := by
    linarith only [hp,hn,le_max_right D.X.x D.Z.x,le_max_right (-D.X.x) (-D.Z.x)]
  exact D.ind (by simp [Row.det,tx,tz])

lemma near_edges : ∀ᶠ y : ℝ in 𝓝 0, 0 ≤ D.L 1 y ∧ 0 ≤ D.L (-1) (-y) := by
  have c : Continuous (fun y : ℝ => |D.v.b.at2 1 y|) := by unfold Row.at2;fun_prop
  have ca : Continuous (fun y : ℝ => |y|) := continuous_id.abs
  have b : ∀ᶠ y : ℝ in 𝓝 0, |y| < |D.v.b.at2 1 y| :=
    ca.continuousAt.eventually_lt c.continuousAt (by simpa using abs_pos.mpr (other_nonzero m h))
  filter_upwards [b,ca.continuousAt.eventually_lt_const (by simpa using D.u.lo : |(0:ℝ)| < D.u.θ),
    ca.continuousAt.eventually_lt_const
      (by simpa using sub_pos.mpr D.u.hi : |(0:ℝ)| < 1-D.u.θ)] with y hb hy ht
  have a : 0 ≤ D.L 1 y + D.L (-1) (-y) := by
    rw [Model.L,Model.L,Row.at2_neg,Row.at2_neg]
    linarith only [le_max_left (D.X.at2 1 y) (D.Z.at2 1 y),
      le_max_left (-(D.X.at2 1 y)) (-(D.Z.at2 1 y))]
  have e := center_pair m h hy ht hb.le 0 1
  have f := center_pair m h hy ht hb.le 0 (-1)
  rw [neg_zero] at e
  rw [neg_zero,neg_neg] at f
  constructor
  · rcases e with e|e
    · exact drop_neg e
    linarith only [a,drop_pos e]
  rcases f with f|f
  · linarith only [a,drop_pos f]
  exact drop_neg f

lemma strict_edges : 0 < D.L 1 0 ∧ 0 < D.L (-1) (-0) := by
  obtain ⟨p,n⟩ := (eventually_and.mp (near_edges m h))
  have i : D.X.neg.det D.Z.neg ≠ 0 := by simpa [Row.neg,Row.det] using D.ind
  have a := edge D.ind (by
    filter_upwards [p] with y hy
    rw [Model.L] at hy
    linarith only [hy])
  have b := edge i (by
    filter_upwards [n] with y hy
    rw [Model.L,Row.at2_neg,Row.at2_neg] at hy
    simp only [Row.at2,Row.neg,neg_mul,neg_add] at hy ⊢
    linarith only [hy])
  simp only [Model.L,Row.at2_neg,Row.at2_x,Row.neg] at a b ⊢
  constructor <;> linarith only [a,b]

end MaxFive.TwinDup.Corner
end
end

/- CaseSeamTouch -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.TwinDup

private lemma touch_inj {a b t : ℝ} {K : ℝ → ℝ}
    (h : K 0 + b ≠ 0) (hc : ContinuousAt K 0)
    (ht : K t + b < 0 ↔ K 0 + b < 0)
    (e : rel (K t + a) - rel (K t + b) < rel (K 0 + a) - rel (K 0 + b)) :
    ∀ᶠ r : ℝ in 𝓝 0, rel (K r + a) - rel (K r + b) =
      rel (K 0 + a) - rel (K 0 + b) → K r = K 0 := by
  rcases h.lt_or_gt with l|l
  · rw [rel_of_nonpos (ht.mpr l).le,rel_of_nonpos l.le] at e
    have p : 0 < K 0 + a := lt_of_not_ge fun n => by
      rw [rel_of_nonpos n] at e
      linarith only [e,rel_nonneg (K t + a)]
    filter_upwards [hc.eventually_lt_const (show K 0 < -b by linarith only [l]),
      hc.eventually_const_lt (show -a < K 0 by linarith only [p])] with r hr hs
    intro f
    rw [rel_of_nonpos l.le,rel_of_nonneg p.le,
      rel_of_nonpos (show K r+b ≤ 0 by linarith only [hr]),
      rel_of_nonneg (show 0 ≤ K r+a by linarith only [hs])] at f
    linarith only [f]
  have k := le_of_not_gt (mt ht.mp l.not_gt)
  rw [rel_of_nonneg k,rel_of_nonneg l.le] at e
  have p : K 0 + a < 0 := lt_of_not_ge fun n => by
    rw [rel_of_nonneg n] at e
    linarith only [e,le_rel (K t + a)]
  filter_upwards [hc.eventually_const_lt (show -b < K 0 by linarith only [l]),
    hc.eventually_lt_const (show K 0 < -a by linarith only [p])] with r hr hs
  intro f
  rw [rel_of_nonneg l.le,rel_of_nonpos p.le,
    rel_of_nonneg (show 0 ≤ K r+b by linarith only [hr]),
    rel_of_nonpos (show K r+a ≤ 0 by linarith only [hs])] at f
  linarith only [f]

private lemma touch_half {p q a b c d : ℝ} {K : ℝ → ℝ} (hp : 0 < p) (hq : 0 < q)
    (hc : ContinuousAt K 0)
    (f : ∀ᶠ r : ℝ in 𝓝 0, rel (r+p)-rel r = c + (rel (K r+a)-rel (K r+b)))
    (g : ∀ᶠ r : ℝ in 𝓝 0, rel (-r+q)-rel (-r) = d + (rel (K r-a)-rel (K r-b))) :
    K 0 + b = 0 := by
  by_contra h
  change K 0 + b ≠ 0 at h
  have f₀ := f.self_of_nhds
  have g₀ := g.self_of_nhds
  rw [zero_add,rel_of_nonneg hp.le,rel_of_nonneg le_rfl] at f₀
  rw [neg_zero,zero_add,rel_of_nonneg hq.le,rel_of_nonneg le_rfl] at g₀
  have sign : ∀ᶠ r : ℝ in 𝓝 0, K r + b < 0 ↔ K 0 + b < 0 := by
    rcases h.lt_or_gt with l|l
    · filter_upwards [hc.eventually_lt_const (show K 0 < -b by linarith only [l])] with r hr
      exact iff_of_true (by linarith only [hr]) l
    filter_upwards [hc.eventually_const_lt (show -b < K 0 by linarith only [l])] with r hr
    exact iff_of_false (by linarith only [hr]) l.not_gt
  have left : ∀ᶠ t : ℝ in 𝓝[<] 0, t < 0 := eventually_mem_nhdsWithin
  have e := f.and (sign.and (eventually_gt_nhds (neg_lt_zero.mpr hp)))
  obtain ⟨t,ht,ft,st,lt⟩ := (left.and (e.filter_mono nhdsWithin_le_nhds)).exists
  rw [rel_of_nonpos ht.le,rel_of_nonneg (by linarith only [lt] : 0 ≤ t+p)] at ft
  have k := touch_inj (a := a) h hc st (by linarith only [ft,ht,f₀])
  have right : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := eventually_mem_nhdsWithin
  have i := f.and (g.and (k.and (eventually_lt_nhds hq)))
  obtain ⟨r,hr,fr,gr,kr,lr⟩ := (right.and (i.filter_mono nhdsWithin_le_nhds)).exists
  rw [rel_of_nonneg hr.le,rel_of_nonneg (add_nonneg hr.le hp.le)] at fr
  rw [kr (by linarith only [fr,f₀]),rel_of_nonpos (neg_nonpos.mpr hr.le),
    rel_of_nonneg (by linarith only [lr] : 0 ≤ -r+q)] at gr
  linarith only [gr,g₀,hr]

/-- Two opposite ramps can meet only at the shared endpoint. If the
subtracted hinge stays in one state, the first ramp would be locally
injective in its argument on the side where it is flat. -/
theorem touch {p q a b c d : ℝ} {K : ℝ → ℝ} (hp : 0 < p) (hq : 0 < q)
    (hc : ContinuousAt K 0)
    (f : ∀ᶠ r : ℝ in 𝓝 0, rel (r+p)-rel r = c + (rel (K r+a)-rel (K r+b)))
    (g : ∀ᶠ r : ℝ in 𝓝 0, rel (-r+q)-rel (-r) = d + (rel (K r-a)-rel (K r-b))) :
    b = 0 := by
  have h := touch_half hp hq hc f g
  have hn : Tendsto (fun r : ℝ => -r) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).neg
  have hK : ContinuousAt (fun r => K (-r)) 0 := by
    change Tendsto _ _ (𝓝 (K (-0)))
    rw [neg_zero]
    exact hc.tendsto.comp hn
  have l := touch_half (a := -a) (b := -b) (c := d) (d := c) hq hp hK
    (by simpa only [neg_neg,sub_eq_add_neg] using hn.eventually g)
    (by simpa only [sub_neg_eq_add] using hn.eventually f)
  rw [neg_zero] at l
  linarith only [h,l]

end MaxFive.TwinDup
end
end

/- CaseCornerTouch -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.TwinDup.Corner

variable {D : Model} {u v : Site} (m : Center D u v) (h : Junction D u v 1)
include m h

lemma center_touch {a b c d y : ℝ} (hp : 0 < D.L 1 y) (hn : 0 < D.L (-1) (-y))
    (f : ∀ r, change D.u (h.J r 1 y) (D.u.b.at2 1 y) 1 = c)
    (g : ∀ r, change D.u (h.J r 1 y) (-(D.u.b.at2 1 y)) (-1) = d)
    (p : ∀ k, change D.v k (D.v.b.at2 1 y) y = diff k a b)
    (n : ∀ k, change D.v k (-(D.v.b.at2 1 y)) (-y) = diff k (-a) (-b)) : b = 0 := by
  apply touch (a := a) (c := h.C 1 y + c) (d := h.C (-1) (-y) + d)
    (K := fun r => h.K r 1 y) hp hn (h.cv.line 1 y).continuousAt
  · refine Eventually.of_forall fun r => ?_
    have e := center_rise m h r 1 y
    rw [f,p] at e
    exact e
  refine Eventually.of_forall fun r => ?_
  have e := center_rise m h (-r) (-1) (-y)
  rw [h.eu,h.ev,Row.at2_neg,Row.at2_neg,g,n] at e
  simpa only [shift,diff,sub_eq_add_neg] using e

lemma sign_pos : D.v.s = 1 := by
  rcases D.v.sign with e|e
  · exact e
  exfalso
  have a := m.first 1 0
  rw [mid_x] at a
  have j (r : ℝ) := h.fixed (by linarith only [a]) r
  obtain ⟨hp,hn⟩ := strict_edges m h
  apply other_nonzero m h
  apply center_touch m h (a := 0)
    (c := change D.u (D.u.θ-1/2) (D.u.b.at2 1 0) 1)
    (d := change D.u (D.u.θ-1/2) (-(D.u.b.at2 1 0)) (-1)) hp hn
  · intro r;rw [j]
  · intro r;rw [j]
  · intro k;simp [change,diff,e]
  intro k;simp [change,diff,e]

lemma margins : ∀ᶠ y : ℝ in 𝓝 0, 0 < D.L 1 y ∧ 0 < D.L (-1) (-y) ∧
    |y| < D.u.θ ∧ |y| < 1-D.u.θ ∧ |y|-D.u.b.at2 1 y < D.u.θ ∧
    |y|-D.u.b.at2 1 y < 1-D.u.θ := by
  have cp : Continuous (fun y : ℝ => D.L 1 y) := by unfold Model.L Row.at2;fun_prop
  have cn : Continuous (fun y : ℝ => D.L (-1) (-y)) := by unfold Model.L Row.at2;fun_prop
  have ca : Continuous (fun y : ℝ => |y|) := continuous_id.abs
  have cd : Continuous (fun y : ℝ => |y|-D.u.b.at2 1 y) := by unfold Row.at2;fun_prop
  obtain ⟨hp,hn⟩ := strict_edges m h
  refine (cp.continuousAt.eventually_const_lt hp).and
    ((cn.continuousAt.eventually_const_lt hn).and
    ((ca.continuousAt.eventually_lt_const ?_).and
    ((ca.continuousAt.eventually_lt_const ?_).and
    ((cd.continuousAt.eventually_lt_const ?_).and (cd.continuousAt.eventually_lt_const ?_)))))
  · simpa using D.u.lo
  · simpa using sub_pos.mpr D.u.hi
  · simp only [abs_zero,Row.at2_x];linarith only [m.bx,D.u.lo]
  simp only [abs_zero,Row.at2_x];linarith only [m.bx,D.u.hi]

theorem impossible : False := by
  have su : D.u.s=1 := sign_pos m.swap h.swap
  have sv := sign_pos m h
  have ne : ∀ᶠ y : ℝ in 𝓝[≠] 0, y ≠ 0 := eventually_mem_nhdsWithin
  obtain ⟨y,ny,hp,hn,hy,ht,ly,lt⟩ :=
    (ne.and ((margins m h).filter_mono nhdsWithin_le_nhds)).exists
  have z : y/2 = 0 := by
    apply center_touch m h (a := D.v.b.at2 1 y + y/2)
      (c := D.u.b.at2 1 y) (d := 0) hp hn
    · intro r
      obtain ⟨l,_⟩ := abs_le.mp (center_inner m h hy ht r)
      simp only [change,diff,su,one_mul]
      rw [rel_of_nonneg (show 0 ≤ h.J r 1 y + (D.u.b.at2 1 y + 1/2)
            by linarith only [l,ly]),
        rel_of_nonneg (show 0 ≤ h.J r 1 y + 1/2 by linarith only [l,hy])]
      ring
    · intro r
      obtain ⟨_,k⟩ := abs_le.mp (center_inner m h hy ht r)
      simp only [change,diff,su,one_mul]
      rw [rel_of_nonpos (show h.J r 1 y + (-D.u.b.at2 1 y + -1/2) ≤ 0
            by linarith only [k,lt]),
        rel_of_nonpos (show h.J r 1 y + -1/2 ≤ 0 by linarith only [k,ht]),sub_zero]
    · intro k;simp only [change,sv,one_mul]
    intro k
    simp only [change,sv,one_mul,neg_div,neg_add]
  exact ny (by linarith only [z])

end MaxFive.TwinDup.Corner
end
end

/- CaseCorner -/
section
noncomputable section
namespace MaxFive.TwinDup

variable {D : Model} {u v p q : Site}

private lemma corner_equal (hp : Fit D p 0) (hq : Fit D q D.L)
    (hup : Pair D u p) (hvq : Pair D v q) (pt : 0 < p.T) (qt : 0 < q.T)
    (hu : u.u=v.u) (hv : u.v=v.v) : False := by
  have eq (x y : ℝ) : D.X.at2 x y = D.Z.at2 x y := by
    have eu := hup.u x y
    have ev := hup.v x y
    rw [hu] at eu
    rw [hv] at ev
    have c := add_left_cancel (eu.trans (hvq.u x y).symm)
    have d := add_left_cancel (ev.trans (hvq.v x y).symm)
    have a := hp.sum_pos x y
    have b := hq.sum_pos x y
    simp only [Pi.zero_apply,D.A_zero pt,c,d,zero_add] at a
    rw [D.Lsum,D.A_zero qt,D.A_zero qt,← a] at b
    exact sub_eq_zero.mp (abs_eq_zero.mp (by linarith only [b]))
  have x : D.X.x=D.Z.x := by simpa using eq 1 0
  have y : D.X.y=D.Z.y := by simpa using eq 0 1
  exact D.ind (by rw [Row.det,x,y,mul_comm,sub_self])

private lemma corner_nonneg {F G : Bi} (hu : Fit D u F) (hp : Fit D p G)
    (hup : Pair D u p) : 0 ≤ D.u.b.x := by
  have a := hup.u 1 0
  simp only [Row.at2_x] at a
  exact (add_nonneg ((abs_nonneg _).trans hu.axis_nonneg)
    ((abs_nonneg _).trans hp.axis_nonneg)).trans_eq a

private lemma corner_mid {a b : Row} (e : a=b.neg) (x y : ℝ) : mid a b x y = 0 := by
  rw [e,mid,Row.neg,Row.at2,Row.at2]
  ring

/-- The negative junction cannot be positive on both carriers with its
opposite positive on the first. Here u is the side with a zero opposite
germ and v the side with the two-piece opposite germ. -/
theorem Junction.corner (h : Junction D u v 1) (hu : Fit D u 0) (hv : Fit D v 0)
    (hp : Fit D p 0) (hq : Fit D q D.L) (hup : Pair D u p) (hvq : Pair D v q)
    (du : Dual u) (dv : Dual v) (pt : 0 < p.T) (qt : 0 < q.T) : False := by
  rcases dry_same hu hv (du.dry D) (dv.dry D) with ⟨a,b⟩|⟨a,b⟩
  · exact corner_equal hp hq hup hvq pt qt a b
  exact Corner.impossible ⟨corner_mid a,corner_mid b,corner_nonneg hu hp hup,
    corner_nonneg hu.swap hp.swap hup.swap⟩ h

end MaxFive.TwinDup
end
end

/- TwinDupCorners -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.TwinDup


namespace Frame
variable {m : Twin} {C : Chart m.oddData} (A : Frame C)
variable {a b t e : ℝ}

lemma sq_pos (ht : |t|=1)
    (p : A.F.Good (C.y (1+e) t 0 0)) (n : A.F.Good (C.y (1-e) t 0 0))
    (he : 0 < e) (he' : e < 1) :
    Square A.D (A.site (1-e) t) (A.site (1+e) t)
      (A.site (-(1-e)) (-t)) (A.site (-(1+e)) (-t)) := by
  refine ⟨A.exactH,A.fit0 _ _ n ?_,A.fitL _ _ p ?_,A.fit0 _ _ (A.good_neg n) ?_,
    A.fit0 _ _ (A.good_neg p) ?_,A.pair _ _ n,A.pair _ _ p⟩
  · linarith only [ht,he]
  · linarith only [ht,he]
  · rw [abs_neg];linarith only [ht,he']
  · rw [abs_neg];linarith only [ht,he]

lemma sq_neg (ht : |t|=1)
    (p : A.F.Good (C.y (-1+e) t 0 0)) (n : A.F.Good (C.y (-1-e) t 0 0))
    (he : 0 < e) (he' : e < 1) :
    Square A.D (A.site (-1+e) t) (A.site (-(-1-e)) (-t))
      (A.site (-(-1+e)) (-t)) (A.site (-1-e) t) := by
  refine ⟨A.exactH,A.fit0 _ _ p ?_,A.fitL _ _ (A.good_neg n) ?_,A.fit0 _ _ (A.good_neg p) ?_,
    A.fit0 _ _ n ?_,A.pair _ _ p,(A.pair _ _ n).symm⟩
  · linarith only [ht,he']
  · rw [abs_neg];linarith only [ht,he]
  · rw [abs_neg];linarith only [ht,he]
  · linarith only [ht,he]

lemma clean_pos (ht : |t|=1) (d : Dual (A.site 1 t)) : False := by
  obtain ⟨e,⟨p,n,he,he'⟩,⟨pt,nt⟩,pn,nn⟩ :=
    ((A.near_all (s:=1) ht).and ((pos_sides (A.contTN t).1 d.1).and
      (pos_sides (A.contTN t).2 d.2))).exists
  exact (A.sq_pos ht p n he he').positive ⟨nt,nn⟩ ⟨pt,pn⟩

lemma clean_neg (h : m.TwoInside a b) (ht : |t|=1) (d : Dual (A.site (-1) t)) : False := by
  have ev := (A.near_all (s:= -1) ht).and ((pos_sides (A.contTN t).1 d.1).and
    (pos_sides (A.contTN t).2 d.2))
  rcases (A.nonneg 1 (-t)).1.eq_or_lt with f|g
  · obtain ⟨e,⟨p,n,he,he'⟩,⟨pt,nt⟩,pn,nn⟩ := ev.exists
    have z : (A.site (-(-1)) (-t)).T=0 := by rw [neg_neg,f]
    have k := A.opposite_rise h (by norm_num : |(-1:ℝ)|=1) ht he he' z
    exact (A.sq_neg ht p n he he').negative ⟨pt,pn⟩ ⟨nt,nn⟩ k
  have c : Continuous (fun s : ℝ => (A.site (-s) (-t)).T) :=
    (A.contTN (-t)).1.comp continuous_neg
  have l := pos_sides c (s := -1) (by simpa only [neg_neg] using g)
  have j := A.junction h (σ:=1) ht d.1 (.inl ⟨rfl,d.2,g⟩)
  obtain ⟨e,⟨⟨p,n,he,he'⟩,⟨pt,nt⟩,pn,nn⟩,⟨wt,st⟩,⟨k⟩⟩ := (ev.and (l.and j)).exists
  have q := A.sq_neg ht p n he he'
  exact k.corner q.hy q.hr q.hw q.hs q.yw q.sr.symm ⟨pt,pn⟩ ⟨nt,nn⟩ wt st

theorem clean_all (h : m.TwoInside a b) : A.Clean := by
  intro s t hs ht
  rcases le_total 0 s with p|p
  · rw [abs_of_nonneg p] at hs
    rw [hs]
    exact A.clean_pos ht
  rw [abs_of_nonpos p] at hs
  rw [show s = -1 by linarith only [hs]]
  exact A.clean_neg h ht

end Frame

end MaxFive.TwinDup
end
end

/- CaseSpareSat -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.TwinDup

variable {D : Model} {u v w r : Site} {U V W R : Bi}

lemma spare_row (p : Row) : Continuous (fun y : ℝ => p.at2 1 y) := by
  unfold Row.at2
  fun_prop

lemma spare_t_active {z : Site} {M : Bi} (h : Fit D z M) (t : z.T=0) (n : 0<z.N)
    (k : D.u.K 1 0 = D.u.θ-1/2) (a : 0 < z.u.x) :
    ∀ᶠ y : ℝ in 𝓝 0, D.f z 1 y + D.f z (-1) (-y) = -2*D.kt 1 y := by
  obtain ⟨hp,hm⟩ := h.axis_active k a
  have b : 0 < D.f z (-1) (-0) := by simpa only [neg_zero] using hm
  rw [t_only D t n] at hp
  rw [t_only D t n,D.t_even,Row.at2_neg] at b
  have g := (D.t_cont.slope.add (spare_row z.t)).neg.continuousAt.eventually_const_lt
    ((lt_max_iff.mp hp).resolve_left (lt_irrefl _))
  have f := (D.t_cont.slope.add (spare_row z.t).neg).neg.continuousAt.eventually_const_lt
    ((lt_max_iff.mp b).resolve_left (lt_irrefl _))
  filter_upwards [g,f] with y hy hz
  apply t_sum D t n
  · rw [t_only D t n]
    exact lt_of_lt_of_le hy (le_rel _)
  · rw [t_only D t n,D.t_even,Row.at2_neg]
    exact lt_of_lt_of_le hz (le_rel _)

lemma spare_full {i : Arm} {p : Row} (k : i.K 1 0 = i.θ-1/2)
    (a : max i.θ (1-i.θ) < p.x) :
    ∀ᶠ y : ℝ in 𝓝 0,
      i.rho p 1 y 1 = 1 ∧ i.rho p (-1) (-y) (-1) = 0 := by
  obtain ⟨a,b⟩ := max_lt_iff.mp a
  have g : (1:ℝ)/2 < i.K 1 0 + p.at2 1 0 := by rw [Row.at2_x,k];linarith only [b]
  have h : i.K 1 0 + -p.at2 1 0 < -1/2 := by rw [Row.at2_x,k];linarith only [a]
  filter_upwards [(i.cont.slope.add (spare_row p)).continuousAt.eventually_const_lt g,
    (i.cont.slope.add (spare_row p).neg).continuousAt.eventually_lt_const h] with y hp hm
  simp only [Arm.rho,Arm.center,i.even 1 y,Row.at2_neg,abs_neg,abs_one,div_one]
  exact ⟨clip_top hp.le,clip_bot hm.le⟩

lemma spare_sat_eq {a b c d p q y : ℝ} (hy : y ≠ 0)
    (h : 1 + y*(a-b) = p-q + y*(c-d)) (hp : p ≤ 1) (hq : 0 ≤ q)
    (h₁ : y*c ≤ y*a) (h₂ : y*b ≤ y*d) :
    a=c ∧ b=d ∧ p=1 ∧ q=0 := by
  refine ⟨mul_left_cancel₀ hy ?_,mul_left_cancel₀ hy ?_,?_,?_⟩ <;>
    linarith only [h,hp,hq,h₁,h₂]

lemma Fit.fsum {z : Site} {M : Bi} (h : Fit D z M) (y : ℝ) :
    D.f z 1 y + D.f z (-1) (-y) =
      D.u.rho z.u 1 y 1 - D.u.rho z.u (-1) (-y) (-1) +
      y * (D.v.rho z.v 1 y y - D.v.rho z.v (-1) (-y) (-y)) := by
  rw [h.rho,h.rho]
  ring

lemma Arm.rho_mono (i : Arm) {p q : Row} {x y : ℝ} (z : ℝ)
    (h : p.at2 x y ≤ q.at2 x y) : i.rho p x y z ≤ i.rho q x y z := by
  unfold Arm.rho Arm.center
  exact clip_mono (div_le_div_of_nonneg_right (by linarith only [h]) (abs_nonneg _))

def FixedReverse (D : Model) (w r : Site) (y : ℝ) : Prop :=
  D.v.rho w.v 1 y y = D.v.rho r.v 1 y y ∧
  D.v.rho w.v (-1) (-y) (-y) = D.v.rho r.v (-1) (-y) (-y) ∧
  D.u.rho w.u 1 y 1 = 1 ∧ D.u.rho w.u (-1) (-y) (-1) = 0 ∧
  D.u.rho r.u 1 y 1 = 1 ∧ D.u.rho r.u (-1) (-y) (-1) = 0

namespace Quartet
variable (q : Quartet D u v w r U V W R)
include q

lemma sat_reverse (a : 0 < v.u.x) :
    ∀ᶠ y : ℝ in 𝓝 0,
      0 < y * (v.v.at2 1 y - u.v.at2 1 y) → FixedReverse D w r y := by
  have ha : max D.u.θ (1-D.u.θ) < w.u.x := by
    rw [q.wx0]
    linarith only [(q.floor a).1,a]
  have hw : 0 < w.u.x := D.u.lo.trans ((le_max_left _ _).trans_lt ha)
  have hr : 0 < r.u.x := by
    rw [q.rx]
    exact D.u.lo.trans_le ((le_max_left _ _).trans (q.floor a).1)
  filter_upwards [spare_full q.ku ha,spare_t_active q.hw q.tw q.nw q.ku hw,
    spare_t_active q.hr q.tr q.nr q.ku hr] with y hf ew er
  intro h
  have e := ew.trans er.symm
  rw [q.hw.fsum,q.hr.fsum,hf.1,hf.2,sub_zero] at e
  have t : 0 < y*(w.v.at2 1 y - r.v.at2 1 y) := by
    rw [show w.v.at2 1 y - r.v.at2 1 y = v.v.at2 1 y - u.v.at2 1 y by
      linarith only [q.huw.v 1 y,q.hvr.v 1 y]]
    exact h
  have hy : y ≠ 0 := left_ne_zero_of_mul t.ne'
  have p : y*D.v.rho r.v 1 y y ≤ y*D.v.rho w.v 1 y y := by
    rcases mul_pos_iff.mp t with ⟨j,k⟩ | ⟨j,k⟩
    · exact mul_le_mul_of_nonneg_left (D.v.rho_mono _ (sub_pos.mp k).le) j.le
    · exact mul_le_mul_of_nonpos_left (D.v.rho_mono _ (sub_neg.mp k).le) j.le
  have m : y*D.v.rho w.v (-1) (-y) (-y) ≤ y*D.v.rho r.v (-1) (-y) (-y) := by
    rcases mul_pos_iff.mp t with ⟨j,k⟩ | ⟨j,k⟩
    · exact mul_le_mul_of_nonneg_left (D.v.rho_mono _ (by
        rw [Row.at2_neg,Row.at2_neg];exact neg_le_neg (sub_pos.mp k).le)) j.le
    · exact mul_le_mul_of_nonpos_left (D.v.rho_mono _ (by
        rw [Row.at2_neg,Row.at2_neg];exact neg_le_neg (sub_neg.mp k).le)) j.le
  obtain ⟨e₁,e₂,e₃,e₄⟩ := spare_sat_eq hy e (clip_le _) (clip_nonneg _) p m
  exact ⟨e₁,e₂,hf.1,hf.2,e₃,e₄⟩

lemma intermediate (a : 0 < v.u.x) (_d : u.v.x ≠ v.v.x) :
    ∀ᶠ y : ℝ in 𝓝[≠] 0, 0 < y*(v.v.x-u.v.x) →
      D.v.rho w.v 1 y y = D.v.rho r.v 1 y y ∧
      D.v.rho w.v (-1) (-y) (-y) = D.v.rho r.v (-1) (-y) (-y) ∧
      D.u.rho w.u 1 y 1 = 1 ∧ D.u.rho w.u (-1) (-y) (-1) = 0 ∧
      D.u.rho r.u 1 y 1 = 1 ∧ D.u.rho r.u (-1) (-y) (-1) = 0 := by
  filter_upwards [(q.sat_reverse a).filter_mono nhdsWithin_le_nhds] with y h
  intro e
  apply h
  have eu : u.v.y = 0 := q.swap.ux
  have ev : 0 ≤ v.v.y := q.hv.swap.u_nonneg
  unfold Row.at2
  rw [eu]
  linarith only [e,mul_nonneg ev (sq_nonneg y)]

end Quartet

end MaxFive.TwinDup
end
end

/- CaseSpareAnti -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.TwinDup

variable {D : Model} {u v w r : Site} {U V W R : Bi}

lemma spare_samples {P : ℝ → Prop} (h : ∀ᶠ y : ℝ in 𝓝[≠] 0, P y) :
    (∃ y, 0 < y ∧ P y) ∧ (∃ y, y < 0 ∧ P y) := by
  have hp : ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y := eventually_mem_nhdsWithin
  have hm : ∀ᶠ y : ℝ in 𝓝[<] 0, y < 0 := eventually_mem_nhdsWithin
  exact ⟨(hp.and (h.filter_mono (nhdsGT_le_nhdsNE _))).exists,
    (hm.and (h.filter_mono (nhdsLT_le_nhdsNE _))).exists⟩

lemma spare_avoid {a b : ℝ} (h : ¬ (a=0 ∧ b=0)) :
    ∀ᶠ y : ℝ in 𝓝[≠] 0, a+b*y ≠ 0 := by
  by_cases e : a=0
  · have f : b ≠ 0 := fun f => h ⟨e,f⟩
    have hn : ∀ᶠ y : ℝ in 𝓝[≠] 0, y ≠ 0 := eventually_mem_nhdsWithin
    filter_upwards [hn] with y hy
    rw [e,zero_add]
    exact mul_ne_zero f hy
  have c : Continuous (fun y : ℝ => a + b*y) := by fun_prop
  exact (c.continuousAt.eventually_ne (by simpa using e)).filter_mono nhdsWithin_le_nhds

lemma Changes.avoid (h : Changes u v) (s t : ℝ) (hs : s ≠ 0) :
    ∀ᶠ y : ℝ in 𝓝[≠] 0,
      s*(v.u.at2 1 y - u.u.at2 1 y) + t*(v.v.at2 1 y - u.v.at2 1 y) ≠ 0 := by
  have g : ¬ (s*(v.u.x-u.u.x) + t*(v.v.x-u.v.x) = 0 ∧
      s*(v.u.y-u.u.y) + t*(v.v.y-u.v.y) = 0) := by
    rintro ⟨a,b⟩
    have e : v.u.at2 (v.v.y-u.v.y) (u.v.x-v.v.x) = u.u.at2 (v.v.y-u.v.y) (u.v.x-v.v.x) := by
      apply mul_left_cancel₀ hs
      unfold Row.at2
      linear_combination (v.v.y-u.v.y)*a + (u.v.x-v.v.x)*b
    obtain ⟨x,y⟩ := h _ _ e (by unfold Row.at2;ring)
    exact h.swap.off (sub_eq_zero.mp x) (sub_eq_zero.mp y).symm
  filter_upwards [spare_avoid g] with y hy
  intro eq
  apply hy
  unfold Row.at2 at eq
  linear_combination eq

lemma spare_clip_inv {q : ℝ} (a : clip q = 1) : 1/2 ≤ q := by
  have e : 0 < clip q := by rw [a];norm_num
  have h := (lt_max_iff.mp e).resolve_left (lt_irrefl _)
  rw [clip,max_eq_right h.le] at a
  linarith only [a,min_le_right (1:ℝ) (1/2+q)]

lemma spare_clip_inv_bot {q : ℝ} (a : clip q = 0) : q ≤ -1/2 := by
  have e : clip q < 1 := by rw [a];norm_num
  have h := (min_lt_iff.mp (max_lt_iff.mp e).2).resolve_left (lt_irrefl _)
  rw [clip,min_eq_right h.le] at a
  linarith only [a,le_max_right (0:ℝ) (1/2+q)]

lemma spare_clip_inner {q : ℝ} (a : clip q ≠ 0) (b : clip q ≠ 1) :
    clip q = 1/2+q := by
  apply clip_mid
  rw [abs_le]
  constructor
  · by_contra! e
    exact a (clip_bot (by linarith only [e]))
  · exact le_of_not_gt fun e => b (clip_top e.le)

lemma Arm.neg_full (i : Arm) (p : Row) (x y z : ℝ) (hz : z ≠ 0)
    (h : i.rho p x y z = 1) :
    i.neg p x y z = i.s * (i.center p x y - i.s*z/2) := by
  have l := (le_div_iff₀ (abs_pos.mpr hz)).mp (spare_clip_inv h)
  have t : i.s*z ≤ |z| := by
    rcases i.sign with e | e
    · rw [e,one_mul];exact le_abs_self _
    · rw [e,neg_one_mul];exact neg_le_abs _
  rw [Arm.neg,rel_of_nonneg (by linarith only [l,t])]

lemma Arm.neg_empty (i : Arm) (p : Row) (x y z : ℝ) (hz : z ≠ 0)
    (h : i.rho p x y z = 0) : i.neg p x y z = 0 := by
  have l := (div_le_iff₀ (abs_pos.mpr hz)).mp (spare_clip_inv_bot h)
  have t : -(i.s*z) ≤ |z| := by
    rcases i.sign with e | e
    · rw [e,one_mul];exact neg_le_abs _
    · rw [e,neg_one_mul,neg_neg];exact le_abs_self _
  rw [Arm.neg,rel_of_nonpos (by linarith only [l,t]),mul_zero]

lemma Arm.neg_same (i : Arm) (p q : Row) (x y z : ℝ) (hz : z ≠ 0)
    (h : i.rho p x y z = i.rho q x y z) :
    i.neg p x y z - i.neg q x y z = 0 ∨
    i.neg p x y z - i.neg q x y z = i.s * (p.at2 x y - q.at2 x y) := by
  by_cases a : i.rho p x y z = 0
  · left
    rw [i.neg_empty _ _ _ _ hz a,i.neg_empty _ _ _ _ hz (h.symm.trans a),sub_zero]
  by_cases b : i.rho p x y z = 1
  · right
    rw [i.neg_full _ _ _ _ hz b,i.neg_full _ _ _ _ hz (h.symm.trans b)]
    unfold Arm.center
    ring
  have t := spare_clip_inner a b
  have s := spare_clip_inner (show i.rho q x y z ≠ 0 by rwa [← h]) (show i.rho q x y z ≠ 1 by rwa [← h])
  unfold Arm.rho at h
  rw [t,s] at h
  have f := (div_left_inj₀ (abs_ne_zero.mpr hz)).mp (add_left_cancel h)
  left
  rw [Arm.neg,Arm.neg,f,sub_self]

lemma Quartet.pick (q : Quartet D u v w r U V W R) (chg : Changes u v) {P : ℝ → Prop}
    (ev : ∀ᶠ y : ℝ in 𝓝[≠] 0, P y) :
    ∃ y : ℝ, 0 < y*(v.v.at2 1 y-u.v.at2 1 y) ∧ P y := by
  obtain ⟨⟨y,hy,py⟩,⟨z,hz,pz⟩⟩ := spare_samples ev
  have eu : u.v.y = 0 := q.swap.ux
  have ev : 0 ≤ v.v.y := q.hv.swap.u_nonneg
  rcases lt_trichotomy u.v.x v.v.x with e | e | e
  · refine ⟨y,mul_pos hy ?_,py⟩
    unfold Row.at2
    rw [eu]
    linarith only [e,mul_nonneg ev hy.le]
  · have t := ev.lt_of_ne fun h => chg.swap.off (h.symm.trans eu.symm) e.symm
    refine ⟨y,mul_pos hy ?_,py⟩
    unfold Row.at2
    rw [eu,e]
    linarith only [mul_pos t hy]
  · refine ⟨z,mul_pos_of_neg_of_neg hz ?_,pz⟩
    unfold Row.at2
    rw [eu]
    linarith only [e,mul_nonpos_of_nonneg_of_nonpos ev hz.le]

lemma Quartet.rev_balance (q : Quartet D u v w r U V W R) (w0 : W=0) (r0 : R=0)
    (y : ℝ) (_hy : y ≠ 0) (h : FixedReverse D w r y) :
    D.u.s*(v.u.at2 1 y - u.u.at2 1 y) +
    (D.v.neg w.v 1 y y - D.v.neg r.v 1 y y) +
    (D.v.neg w.v (-1) (-y) (-y) - D.v.neg r.v (-1) (-y) (-y)) = 0 := by
  obtain ⟨_,_,a,b,c,d⟩ := h
  have e := q.hw.minus 1 y
  have f := q.hw.minus (-1) (-y)
  have g := q.hr.minus 1 y
  have k := q.hr.minus (-1) (-y)
  rw [w0,Pi.zero_apply,Pi.zero_apply,D.B_zero q.nw,D.u.neg_full _ _ _ _ one_ne_zero a] at e
  rw [w0,Pi.zero_apply,Pi.zero_apply,D.B_zero q.nw,D.u.neg_empty _ _ _ _ (neg_ne_zero.mpr one_ne_zero) b,
    Row.at2_neg] at f
  rw [r0,Pi.zero_apply,Pi.zero_apply,D.B_zero q.nr,D.u.neg_full _ _ _ _ one_ne_zero c] at g
  rw [r0,Pi.zero_apply,Pi.zero_apply,D.B_zero q.nr,D.u.neg_empty _ _ _ _ (neg_ne_zero.mpr one_ne_zero) d,
    Row.at2_neg] at k
  unfold Arm.center at e g
  linear_combination -e - f + g + k + D.u.s*(q.hvr.u 1 y) - D.u.s*(q.huw.u 1 y)

theorem Quartet.anti (q : Quartet D u v w r U V W R) (chg : Changes u v)
    (w0 : W=0) (r0 : R=0) : v.u.x = 0 := by
  by_contra bad
  have a := q.hv.u_nonneg.lt_of_ne (Ne.symm bad)
  have s : D.u.s ≠ 0 := by rcases D.u.sign with e|e <;> rw [e] <;> norm_num
  have hn : ∀ᶠ y : ℝ in 𝓝[≠] 0, y ≠ 0 := eventually_mem_nhdsWithin
  obtain ⟨y,h,hy,hs,m,p,n⟩ := q.pick chg (hn.and (((q.sat_reverse a).filter_mono
    nhdsWithin_le_nhds).and ((chg.avoid _ 0 s).and
      ((chg.avoid _ D.v.s s).and (chg.avoid _ (-D.v.s) s)))))
  have hf := hs h
  have b := q.rev_balance w0 r0 y hy hf
  have c := D.v.neg_same _ _ _ _ _ hy hf.1
  have d := D.v.neg_same _ _ _ _ _ (neg_ne_zero.mpr hy) hf.2.1
  have e : w.v.at2 1 y-r.v.at2 1 y = v.v.at2 1 y-u.v.at2 1 y := by
    linarith only [q.huw.v 1 y,q.hvr.v 1 y]
  rw [Row.at2_neg,Row.at2_neg,show -w.v.at2 1 y - -r.v.at2 1 y =
    -(w.v.at2 1 y - r.v.at2 1 y) by ring,e] at d
  rw [e] at c
  rcases c with c|c <;> rcases d with d|d
  · apply m;linarith only [b,c,d]
  · apply n;linarith only [b,c,d]
  · apply p;linarith only [b,c,d]
  · apply m;linarith only [b,c,d]

end MaxFive.TwinDup
end
end

/- CaseSpareOff -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.TwinDup

variable {D : Model} {u v w r : Site} {U V W R : Bi}

lemma spare_vanish {a : ℝ} (e : ∀ᶠ y : ℝ in 𝓝[≠] 0, 0 ≤ a*y) : a = 0 := by
  obtain ⟨⟨y,hy,ey⟩,⟨z,hz,ez⟩⟩ := spare_samples e
  exact le_antisymm (le_of_not_gt fun p => (mul_neg_of_pos_of_neg p hz).not_ge ez)
    (le_of_not_gt fun p => (mul_neg_of_neg_of_pos p hy).not_ge ey)

def Like (x y : ℝ) : Prop := (0 < x ∧ 0 < y) ∨ (x < 0 ∧ y < 0)

lemma spare_straddle {k a b : ℝ} (p : ¬ Like (k+a) (k+b)) (n : ¬ Like (k-a) (k-b)) :
    (|k| ≤ a ∧ b ≤ -|k|) ∨ (|k| ≤ b ∧ a ≤ -|k|) := by
  have e {x y : ℝ} (h : ¬ Like x y) (le : x ≤ y) : x ≤ 0 ∧ 0 ≤ y :=
    ⟨le_of_not_gt fun t => h (.inl ⟨t,t.trans_le le⟩),
     le_of_not_gt fun t => h (.inr ⟨le.trans_lt t,t⟩)⟩
  have f {x y : ℝ} (h : ¬ Like x y) : ¬ Like y x := by
    rintro (⟨u,v⟩ | ⟨u,v⟩)
    · exact h (.inl ⟨v,u⟩)
    · exact h (.inr ⟨v,u⟩)
  rcases le_total a b with t|t
  · obtain ⟨u,v⟩ := e p (by linarith only [t])
    obtain ⟨w,r⟩ := e (f n) (by linarith only [t])
    right
    rw [← neg_le_neg_iff (b := a) (a := -|k|),neg_neg,abs_le,abs_le]
    constructor <;> constructor <;> linarith only [u,v,w,r]
  · obtain ⟨u,v⟩ := e (f p) (by linarith only [t])
    obtain ⟨w,r⟩ := e n (by linarith only [t])
    left
    rw [← neg_le_neg_iff (b := b) (a := -|k|),neg_neg,abs_le,abs_le]
    constructor <;> constructor <;> linarith only [u,v,w,r]

namespace Quartet
variable (q : Quartet D u v w r U V W R)
include q

lemma axis_zero (c : v.u.x = 0) : V 1 0 + V (-1) 0 - (U 1 0 + U (-1) 0) =
    D.v.s * (max |D.v.K 1 0| |v.v.x| - max |D.v.K 1 0| |u.v.x|) := by
  have a := q.hu.sum_pos 1 0
  have b := q.hv.sum_pos 1 0
  simp only [Row.at2_x,q.ux,c,neg_zero,D.A_zero q.du.1,D.A_zero q.tv,
    mul_zero,zero_div,add_zero] at a b
  linarith only [a,b]

lemma no_like (chg : Changes u v) (c : v.u.x = 0) :
    ¬ (Like (D.v.K 1 0 + u.v.x) (D.v.K 1 0 + v.v.x) ∨
       Like (D.v.K 1 0 - u.v.x) (D.v.K 1 0 - v.v.x)) := by
  intro s
  apply chg.off (c.trans q.ux.symm)
  apply sub_eq_zero.mp
  apply spare_vanish
  filter_upwards [(q.hu.near q.ux q.ku).filter_mono nhdsWithin_le_nhds,
    (q.hv.near c q.ku).filter_mono nhdsWithin_le_nhds,
    D.v.ends u.v,D.v.ends v.v] with y a b h g
  obtain ⟨a₁,a₂⟩ := a
  obtain ⟨b₁,b₂⟩ := b
  rw [q.du.dry D] at a₁ a₂
  rcases s with (⟨l,t⟩|⟨l,t⟩)|(⟨l,t⟩|⟨l,t⟩)
  · rw [h.1 l] at a₁
    rw [g.1 t] at b₁
    linarith only [a₁,b₁,D.f_nonneg v 1 y]
  · rw [h.2.1 l] at a₁
    rw [g.2.1 t] at b₁
    linarith only [a₁,b₁,D.f_nonneg v 1 y]
  · rw [h.2.2.1 l] at a₂
    rw [g.2.2.1 t] at b₂
    linarith only [a₂,b₂,D.f_nonneg v (-1) (-y)]
  · rw [h.2.2.2 l] at a₂
    rw [g.2.2.2 t] at b₂
    linarith only [a₂,b₂,D.f_nonneg v (-1) (-y)]

lemma straddle (chg : Changes u v) (c : v.u.x = 0) :
    (|D.v.K 1 0| ≤ u.v.x ∧ v.v.x ≤ -|D.v.K 1 0|) ∨
    (|D.v.K 1 0| ≤ v.v.x ∧ u.v.x ≤ -|D.v.K 1 0|) :=
  spare_straddle (fun h => q.no_like chg c (.inl h)) (fun h => q.no_like chg c (.inr h))

lemma straddle_le (chg : Changes u v) (c : v.u.x = 0) :
    |D.v.K 1 0| ≤ |u.v.x| ∧ |D.v.K 1 0| ≤ |v.v.x| := by
  rcases q.straddle chg c with ⟨a,b⟩|⟨a,b⟩
  · exact ⟨a.trans (le_abs_self _),by linarith only [b,neg_le_abs v.v.x]⟩
  · exact ⟨by linarith only [b,neg_le_abs u.v.x],a.trans (le_abs_self _)⟩

lemma opp_off (chg : Changes u v) (c : v.u.x = 0) (ne : u.v.x ≠ 0) (ne' : v.v.x ≠ 0) :
    v.u.y = -u.u.y := by
  have s : Like (D.v.K 1 0 + u.v.x) (D.v.K 1 0 - v.v.x) ∨
      Like (D.v.K 1 0 - u.v.x) (D.v.K 1 0 + v.v.x) := by
    rcases q.straddle chg c with ⟨a,b⟩|⟨a,b⟩
    · have hu := (lt_of_le_of_ne ((abs_nonneg _).trans a) (Ne.symm ne))
      have hv := (lt_of_le_of_ne (b.trans (neg_nonpos.mpr (abs_nonneg _))) ne')
      rcases le_total 0 (D.v.K 1 0) with e|e
      · exact .inl (.inl ⟨by linarith only [e,hu],by linarith only [e,hv]⟩)
      · exact .inr (.inr ⟨by linarith only [e,hu],by linarith only [e,hv]⟩)
    · have hv := (lt_of_le_of_ne ((abs_nonneg _).trans a) (Ne.symm ne'))
      have hu := (lt_of_le_of_ne (b.trans (neg_nonpos.mpr (abs_nonneg _))) ne)
      rcases le_total 0 (D.v.K 1 0) with e|e
      · exact .inr (.inl ⟨by linarith only [e,hu],by linarith only [e,hv]⟩)
      · exact .inl (.inr ⟨by linarith only [e,hu],by linarith only [e,hv]⟩)
  apply eq_neg_of_add_eq_zero_left
  apply spare_vanish
  filter_upwards [(q.hu.near q.ux q.ku).filter_mono nhdsWithin_le_nhds,
    (q.hv.near c q.ku).filter_mono nhdsWithin_le_nhds,D.v.ends u.v,D.v.ends v.v] with y a b h g
  obtain ⟨a₁,a₂⟩ := a
  obtain ⟨b₁,b₂⟩ := b
  rw [q.du.dry D] at a₁ a₂
  rcases s with (⟨l,t⟩|⟨l,t⟩)|(⟨l,t⟩|⟨l,t⟩)
  · rw [h.1 l] at a₁
    rw [g.2.2.1 t] at b₂
    linarith only [a₁,b₂,D.f_nonneg v (-1) (-y)]
  · rw [h.2.1 l] at a₁
    rw [g.2.2.2 t] at b₂
    linarith only [a₁,b₂,D.f_nonneg v (-1) (-y)]
  · rw [h.2.2.1 l] at a₂
    rw [g.1 t] at b₁
    linarith only [a₂,b₁,D.f_nonneg v 1 y]
  · rw [h.2.2.2 l] at a₂
    rw [g.2.1 t] at b₁
    linarith only [a₂,b₁,D.f_nonneg v 1 y]

theorem flip_off (chg : Changes u v) (c : v.u.x = 0) (u0 : U=0) (v0 : V=0) :
    v.v.x = -u.v.x ∧ v.u.y = -u.u.y := by
  have eq := q.axis_zero c
  obtain ⟨a,b⟩ := q.straddle_le chg c
  simp only [u0,v0,Pi.zero_apply,add_zero,sub_zero,max_eq_right a,max_eq_right b] at eq
  have m := sub_eq_zero.mp ((mul_eq_zero.mp eq.symm).resolve_left D.v.s_ne)
  have d := chg.cross (c.trans q.ux.symm)
  have e := (abs_eq_abs.mp m).resolve_left d
  have h : u.v.x ≠ 0 := by
    intro t
    apply d
    rw [e,t,neg_zero]
  exact ⟨e,q.opp_off chg c h (e.symm ▸ neg_ne_zero.mpr h)⟩

end Quartet

end MaxFive.TwinDup
end
end

/- TwinDupTilt -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.TwinDup


variable {D : Model} {u v w r : Site}

lemma pos_near_mag {i : Arm} {p : Row} (h : |i.K 1 0| < 1/2) (hp : 0 ≤ p.x) :
    ∀ᶠ y : ℝ in 𝓝 0, max |i.K 1 y| |p.at2 1 y+1/2| = p.at2 1 y+1/2 := by
  have l : |i.K 1 0| < p.at2 1 0+1/2 := by rw [Row.at2_x];linarith only [h,hp]
  have c : Continuous (fun y : ℝ => p.at2 1 y+1/2) := (spare_row p).add continuous_const
  filter_upwards [i.cont.slope.abs.continuousAt.eventually_lt c.continuousAt l] with y hy
  rw [abs_of_pos ((abs_nonneg _).trans_lt hy),max_eq_right hy.le]

lemma axis_pos_mag {i : Arm} {p : Row} (h : |i.K 1 0| < 1/2) (hp : 0 ≤ p.x) :
    max |i.K 1 0| |p.x+1/2| = p.x+1/2 := by
  simpa only [Row.at2_x] using (pos_near_mag h hp).self_of_nhds

namespace Quartet
variable (q : Quartet D u v w r 0 0 D.L 0)
include q

lemma tilt_balance (su : D.u.s=1) (sv : D.v.s = -1) :
    ∀ᶠ y : ℝ in 𝓝 0, v.u.at2 1 y - u.u.at2 1 y =
      max |D.v.K 1 y| |v.v.at2 1 y-y/2| - max |D.v.K 1 y| |u.v.at2 1 y-y/2| := by
  have k : |D.u.K 1 0| < 1/2 := by
    rw [q.ku,abs_lt];constructor <;> linarith only [D.u.lo,D.u.hi]
  filter_upwards [pos_near_mag k q.hu.u_nonneg,pos_near_mag k q.hv.u_nonneg] with y a b
  have l := q.hu.sum_pos 1 y
  have m := q.hv.sum_pos 1 y
  simp only [Pi.zero_apply,D.A_zero q.du.1,D.A_zero q.tv,su,sv,one_mul,neg_one_mul,
    neg_div,← sub_eq_add_neg,a,b] at l m
  linarith only [l,m]

lemma tilt_size (su : D.u.s=1) (sv : D.v.s = -1) (cx : 0 < v.u.x) (d : u.v.x ≠ 0) :
    |v.v.x| = |u.v.x| + v.u.x := by
  have h := (q.tilt_balance su sv).self_of_nhds
  have g := (q.du.dry D).off_large q.hu d
  simp only [Row.at2_x,zero_div,sub_zero,q.ux,max_eq_right g] at h
  rcases le_total |D.v.K 1 0| |v.v.x| with e|e
  · rw [max_eq_right e] at h
    linarith only [h]
  · rw [max_eq_left e] at h
    linarith only [h,cx,g]

lemma tilt_block (chg : Changes u v) (su : D.u.s=1) (sv : D.v.s = -1) (cx : 0 < v.u.x)
    (d : u.v.x ≠ 0) {s : ℝ} (hs : s=1 ∨ s = -1)
    (hu : s*u.v.x=|u.v.x|) (hv : s*v.v.x=|v.v.x|) : False := by
  have a := q.tilt_size su sv cx d
  have b := (q.du.dry D).off_large q.hu d
  have eq : s * (v.v.x - u.v.x) = v.u.x - u.u.x := by
    rw [mul_sub,hu,hv,q.ux];linarith only [a]
  have cv : Continuous (fun y : ℝ => s*(v.v.at2 1 y-y/2)) :=
    continuous_const.mul ((spare_row v.v).sub (continuous_id.div_const _))
  have l : |D.v.K 1 0| < s*(v.v.at2 1 0 - 0/2) := by
    rw [Row.at2_x,zero_div,sub_zero,hv,a]
    linarith only [cx,b]
  have bound : ∀ᶠ y : ℝ in 𝓝[≠] 0,
      0 ≤ (s*(v.v.y-u.v.y)-(v.u.y-u.u.y))*y := by
    filter_upwards [(q.tilt_balance su sv).filter_mono nhdsWithin_le_nhds,
      (D.v.cont.slope.abs.continuousAt.eventually_lt cv.continuousAt l).filter_mono
        nhdsWithin_le_nhds] with y g k
    have he : s*(v.v.at2 1 y-y/2) = |v.v.at2 1 y-y/2| := by
      have p := (abs_nonneg _).trans_lt k
      rcases hs with h|h
      · rw [h,one_mul] at p ⊢
        exact (abs_of_pos p).symm
      · rw [h,neg_one_mul] at p ⊢
        exact (abs_of_neg (neg_pos.mp p)).symm
    have hk : |D.v.K 1 y| < s*(v.v.at2 1 y-y/2) := k
    rw [← he,max_eq_right hk.le] at g
    have hu' : s*(u.v.at2 1 y-y/2) ≤ max |D.v.K 1 y| |u.v.at2 1 y-y/2| := by
      apply le_trans _ (le_max_right _ _)
      rcases hs with h|h
      · rw [h,one_mul];exact le_abs_self _
      · rw [h,neg_one_mul];exact neg_le_abs _
    unfold Row.at2 at g hu'
    linarith only [hu',eq,g]
  have vanish := spare_vanish bound
  obtain ⟨y,hy⟩ := (chg.avoid 1 (-s) one_ne_zero).exists
  apply hy
  unfold Row.at2
  linear_combination -eq - y * vanish

theorem tilt (chg : Changes u v) (su : D.u.s=1) (sv : D.v.s = -1) (cx : 0 < v.u.x)
    (d : u.v.x ≠ 0) : u.v.x * v.v.x < 0 ∧ |v.v.x| = |u.v.x| + v.u.x := by
  have a := q.tilt_size su sv cx d
  have b := abs_pos.mp (show 0 < |v.v.x| by rw [a];exact add_pos (abs_pos.mpr d) cx)
  refine ⟨?_,a⟩
  rcases lt_or_gt_of_ne d with e|e <;> rcases lt_or_gt_of_ne b with f|f
  · exact (q.tilt_block chg su sv cx d (.inr rfl)
      (by rw [neg_one_mul,abs_of_neg e]) (by rw [neg_one_mul,abs_of_neg f])).elim
  · exact mul_neg_of_neg_of_pos e f
  · exact mul_neg_of_pos_of_neg e f
  · exact (q.tilt_block chg su sv cx d (.inl rfl)
      (by rw [one_mul,abs_of_pos e]) (by rw [one_mul,abs_of_pos f])).elim

end Quartet

end MaxFive.TwinDup
end
end

/- CaseSpareHeight -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.TwinDup

variable {D : Model} {u v w r : Site} {U V W R : Bi}

def radius (D : Model) (a : ℝ) := max |D.v.K 1 0| |a|
def charge (D : Model) (a : ℝ) :=
  D.u.s * (max |D.u.K 1 0| |a-D.u.s/2| - 1/2)

lemma radius_ge (D : Model) (a : ℝ) : |D.v.K 1 0| ≤ radius D a := le_max_left _ _
lemma radius_ge_abs (D : Model) (a : ℝ) : |a| ≤ radius D a := le_max_right _ _

namespace Quartet
variable (q : Quartet D u v w r U V W R)
include q

lemma ku_small : |D.u.K 1 0| < 1/2 := by
  rw [q.ku,abs_lt]
  constructor <;> linarith only [D.u.lo,D.u.hi]

lemma sum_u : U 1 0 + U (-1) 0 = 2*D.H 1 0 + D.u.s*D.u.θ +
    D.v.s*(D.v.K 1 0 + radius D u.v.x) := by
  have e := q.hu.sum_pos 1 0
  have h : |D.u.s/2| = 1/2 := by
    rcases D.u.sign with s|s <;> rw [s] <;> norm_num
  simp only [neg_zero,q.ux,Row.at2_x,D.A_zero q.du.1,mul_zero,zero_div,add_zero,sub_zero,
    mul_one,zero_add,h,max_eq_right q.ku_small.le] at e
  rw [e,q.ku,sub_add_cancel,radius]

lemma sum_neg {z : Site} {M : Bi} (h : Fit D z M) (n : 0 < z.N) :
    M 1 0 + M (-1) 0 - (U 1 0 + U (-1) 0) =
      charge D z.u.x + D.v.s*(radius D z.v.x - radius D u.v.x) := by
  have e := h.sum_neg 1 0
  simp only [neg_zero,Row.at2_x,D.B_zero n,mul_zero,zero_div,add_zero,sub_zero,mul_one] at e
  rw [e,q.sum_u,charge,radius,radius,q.ku]
  ring

lemma sum_v (s : D.u.s = 1) :
    V 1 0 + V (-1) 0 - (U 1 0 + U (-1) 0) =
      v.u.x + D.v.s*(radius D v.v.x - radius D u.v.x) := by
  have e := q.hv.sum_pos 1 0
  have a := q.hv.u_nonneg
  have g : max |D.u.K 1 0| |v.u.x + 1/2| = v.u.x + 1/2 := by
    rw [abs_of_nonneg (by linarith only [a] : 0 ≤ v.u.x + 1/2),
      max_eq_right (by linarith only [q.ku_small,a])]
  simp only [neg_zero,Row.at2_x,D.A_zero q.tv,mul_zero,zero_div,add_zero,sub_zero,mul_one,s,g] at e
  rw [e,q.sum_u,radius,radius,s,q.ku]
  ring

lemma sum_w (u0 : U = 0) (w0 : W = 0) :
    charge D D.u.b.x + D.v.s*(radius D w.v.x - radius D u.v.x) = 0 := by
  have e := q.sum_neg q.hw q.nw
  simp only [q.wx0,u0,w0,Pi.zero_apply,add_zero,sub_zero] at e
  exact e.symm

lemma charge_neg (s : D.u.s = -1) : charge D D.u.b.x = -D.u.b.x := by
  rw [charge,s,abs_of_nonneg (by linarith only [q.b_nonneg] : 0 ≤ D.u.b.x - -1/2),
    max_eq_right (by linarith only [q.ku_small,q.b_nonneg])]
  ring

lemma charge_big (s : D.u.s = 1) {a : ℝ} (h : max D.u.θ (1-D.u.θ) ≤ a) :
    charge D a = a - 1 := by
  obtain ⟨p,n⟩ := max_le_iff.mp h
  rw [charge,s,abs_of_nonneg (by linarith only [p,n] : 0 ≤ a-1/2),
    max_eq_right (by rw [q.ku,abs_le];constructor <;> linarith only [p,n])]
  ring

lemma charge_delta (s : D.u.s = 1) :
    charge D D.u.b.x - charge D r.u.x = v.u.x := by
  rcases q.hv.u_nonneg.eq_or_lt with a|a
  · rw [q.rx,← a,sub_zero,sub_self]
  have l := (q.floor a).1
  rw [q.rx,q.charge_big s l,q.charge_big s (l.trans (sub_le_self _ a.le))]
  ring

lemma big_of_charge (s : D.u.s=1) (g : 0 < charge D D.u.b.x) :
    charge D D.u.b.x = D.u.b.x-1 := by
  rw [charge,s,one_mul,sub_pos] at g
  have h := (lt_max_iff.mp g).resolve_left q.ku_small.le.not_gt
  have k := (lt_abs.mp h).resolve_right (by linarith only [q.b_nonneg])
  rw [charge,s,abs_of_pos (by linarith only [k] : 0 < D.u.b.x-1/2),
    max_eq_right (q.ku_small.le.trans k.le)]
  ring

lemma small_positive (u0 : U=0) (ex : D.Exact) (s : D.u.s=1) (t : D.v.s=1) :
    D.u.b.x = 0 := by
  have eq := q.sum_u
  simp only [u0,Pi.zero_apply,add_zero,ex 1 0,s,t,one_mul] at eq
  have h : 0 ≤ D.v.K 1 0 + radius D u.v.x := by
    linarith only [neg_le_abs (D.v.K 1 0),radius_ge D u.v.x]
  have bad : 2*D.kn 1 0 < 2*D.kt 1 0 := by linarith only [eq,h,D.u.lo]
  rcases q.hv.u_nonneg.eq_or_lt with a|a
  · apply le_antisymm _ q.b_nonneg
    by_contra! g
    have k := q.kt_sum g
    unfold gain at k
    have f := lt_min (sub_pos.mpr D.u.hi) g
    have j := lt_min D.u.lo g
    linarith only [bad,k,f,j,q.kn_nonneg a.symm]
  obtain ⟨_,k,g⟩ := q.floor a
  linarith only [bad,k,g,min_le_left (1-D.u.θ) v.u.x,min_le_left D.u.θ v.u.x]

lemma small_negative (u0 : U=0) (w0 : W=0) (s : D.u.s= -1) (t : D.v.s= -1) :
    v.u.x=0 := by
  have eq := q.sum_w u0 w0
  rw [q.charge_neg s,t] at eq
  have b : |u.v.x| ≤ 1/2 := (q.du.dry D).swap.off_bound q.hu.swap
  have k := radius_ge D w.v.x
  rcases q.hv.u_nonneg.eq_or_lt with a|a
  · exact a.symm
  obtain ⟨p,n⟩ := max_le_iff.mp (q.floor a).1
  have l : 1/2 < D.u.b.x := by linarith only [a,p,n]
  have j : 0 ≤ radius D w.v.x := (abs_nonneg _).trans k
  have m : radius D u.v.x ≤ radius D w.v.x + 1/2 :=
    max_le (by linarith only [k]) (by linarith only [j,b])
  linarith only [eq,l,m]

lemma same_small (u0 : U=0) (w0 : W=0) (ex : D.Exact) (s : D.u.s=D.v.s) :
    v.u.x = 0 := by
  rcases D.u.sign with t|t
  · have h := q.small_positive u0 ex t (s.symm.trans t)
    exact le_antisymm (q.top_bound.trans_eq h) q.hv.u_nonneg
  · exact q.small_negative u0 w0 t (s.symm.trans t)

end Quartet

end MaxFive.TwinDup
end
end

/- CaseMixed -/
section
noncomputable section
namespace MaxFive.TwinDup

variable {D : Model} {u v w r : Site}

namespace Quartet
variable (q : Quartet D u v w r 0 0 D.L 0)
include q

lemma mixed_swap : Quartet D.swap u.swap v.swap w.swap r.swap 0 0 D.swap.L 0 := by
  rw [← D.L_swap]
  exact q.swap

lemma mixed_signs (ex : D.Exact) (c : 0 < v.u.x) :
    (D.u.s = 1 ∧ D.v.s = -1) ∨ (D.u.s = -1 ∧ D.v.s = 1) := by
  rcases D.u.sign with s|s <;> rcases D.v.sign with t|t
  · exact (c.not_ge (q.top_bound.trans_eq (q.small_positive rfl ex s t))).elim
  · exact .inl ⟨s,t⟩
  · exact .inr ⟨s,t⟩
  have a := t_lower D q.tr q.nr 1 0
  simp only [Model.f,D.B_zero q.nr,neg_zero,add_zero] at a
  have b := q.hr.sum_pos 1 0
  simp only [Pi.zero_apply,neg_zero,Row.at2_x,mul_zero,zero_div,add_zero,mul_one,s,t,ex 1 0] at b
  have h (x y : ℝ) : 0 ≤ x + max |x| |y| := by
    linarith only [neg_le_abs x,le_max_left |x| |y|]
  have k : 2*D.kn 1 0 < 0 := by
    linarith only [(q.floor c).2.2,lt_min (sub_pos.mpr D.u.hi) c,lt_min D.u.lo c]
  exfalso
  linarith only [a,b,k,h (D.u.K 1 0) (r.u.x + -1/2),h (D.v.K 1 0) r.v.x]

lemma mixed_cross_bound (s : D.u.s = -1) (t : D.v.s = 1) (e : u.v.x = 0) :
    v.u.x ≤ |v.v.x| := by
  have a := q.sum_neg q.hw q.nw
  have b := q.sum_neg q.hr q.nr
  have p : 0 ≤ D.L 1 0 + D.L (-1) 0 := by
    have h := D.Lsum 1 0
    rw [neg_zero] at h
    rw [h]
    positivity
  have cr : charge D r.u.x = -r.u.x := by
    rw [charge,s,abs_of_nonneg (by linarith only [q.hr.u_nonneg] : 0 ≤ r.u.x - -1/2),
      max_eq_right (by linarith only [q.hr.u_nonneg,q.ku_small])]
    ring
  simp only [Pi.zero_apply,add_zero,sub_zero,q.wx0,q.charge_neg s,cr,t,one_mul] at a b
  have i : radius D w.v.x ≤ radius D r.v.x + |v.v.x| := by
    apply max_le
    · exact (radius_ge D _).trans (le_add_of_nonneg_right (abs_nonneg _))
    · have h := abs_sub_le D.v.b.x v.v.x 0
      rw [sub_zero,sub_zero] at h
      rw [q.wv,e,sub_zero,q.rv]
      exact h.trans (add_le_add (radius_ge_abs D _) (le_refl _))
  linarith only [i,p,a,b,q.rx]

lemma mixed_off (ex : D.Exact) (c : 0 < v.u.x) (s : D.u.s = -1) (t : D.v.s = 1) :
    u.v.x ≠ 0 := by
  intro e
  have o := q.sum_u
  simp only [Pi.zero_apply,add_zero,e,radius,abs_zero,max_eq_left (abs_nonneg (D.v.K 1 0)),s,t] at o
  have g := q.hv.sum_pos 1 0
  simp only [Pi.zero_apply,Row.at2_x,mul_zero,zero_div,add_zero,mul_one,neg_zero,
    D.A_zero q.tv,sub_zero,s,t] at g
  have x : 1/2 ≤ max |D.u.K 1 0| |v.u.x + -1/2| := by
    linarith only [g,o,q.ku,le_max_left |D.v.K 1 0| |v.v.x|]
  have big : 1 ≤ v.u.x := by
    rcases le_abs.mp ((le_max_iff.mp x).resolve_left q.ku_small.not_ge) with p|p <;>
      linarith only [p,c]
  have k := q.kn_sum c
  have z : max D.u.θ (1-D.u.θ) ≤ v.u.x := by
    exact max_le (D.u.hi.le.trans big) (by linarith only [D.u.lo,big])
  rw [gain_full z] at k
  have he : D.H 1 0 = 0 := by
    rw [ex 1 0]
    linarith only [k,(q.floor c).2.1]
  have kp : 0 ≤ D.v.K 1 0 := by
    by_contra! bad
    rw [abs_of_neg bad] at o
    linarith only [o,he,D.u.lo]
  have kb : |D.v.K 1 0| < 1/2 := by
    linarith only [o,he,abs_of_nonneg kp,D.u.hi]
  rw [abs_of_nonneg (by linarith only [big] : 0 ≤ v.u.x + -1/2),
    max_eq_right (by linarith only [big,q.ku_small])] at g
  linarith only [g,o,q.ku,kb,le_max_right |D.v.K 1 0| |v.v.x|,q.mixed_cross_bound s t e]

theorem mixed (ex : D.Exact) (cx : 0 < v.u.x) (cy : 0 < v.v.y) :
    ((D.u.s = 1 ∧ D.v.s = -1) ∨ (D.u.s = -1 ∧ D.v.s = 1)) ∧ u.v.x ≠ 0 ∧ u.u.y ≠ 0 := by
  have signs := q.mixed_signs ex cx
  have z := (q.du.dry D).off_zero q.hu
  refine ⟨signs,?_⟩
  rcases signs with ⟨s,t⟩|⟨s,t⟩
  · have h : u.u.y ≠ 0 := q.mixed_swap.mixed_off ex.swap cy t s
    exact ⟨fun e => h (z.mp e),h⟩
  · have h := q.mixed_off ex cx s t
    exact ⟨h,fun e => h (z.mpr e)⟩

end Quartet

end MaxFive.TwinDup
end
end

/- CaseGammaTailShift -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.TwinDup

namespace Gamma

private lemma endpoint {f : ℝ → ℝ} {b c : ℝ} (hc : Continuous f) (hn : f 0 ≠ 0)
    (h : ∀ y, rel (f y + c*y) - rel (f y) = b*y) : b = 0 ∨ b = c := by
  have hd : Continuous (fun y => f y + c*y) := hc.add (continuous_const.mul continuous_id)
  have hp : ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y := eventually_mem_nhdsWithin
  rcases hn.lt_or_gt with e|e
  · have k := (hc.continuousAt.eventually_lt_const e).and
      (hd.continuousAt.eventually_lt_const (by simpa using e : f 0+c*0 < 0))
    obtain ⟨y,hy,a,d⟩ := (hp.and (k.filter_mono nhdsWithin_le_nhds)).exists
    have g := h y
    rw [rel_of_nonpos d.le,rel_of_nonpos a.le,sub_self] at g
    exact .inl ((mul_eq_zero.mp g.symm).resolve_right hy.ne')
  · have k := (hc.continuousAt.eventually_const_lt e).and
      (hd.continuousAt.eventually_const_lt (by simpa using e : 0 < f 0+c*0))
    obtain ⟨y,hy,a,d⟩ := (hp.and (k.filter_mono nhdsWithin_le_nhds)).exists
    have g := h y
    rw [rel_of_nonneg d.le,rel_of_nonneg a.le] at g
    exact .inr (mul_right_cancel₀ hy.ne' (by linarith only [g]))

private lemma force {f : Bi} {b c e : ℝ} (hc : Continuous (fun y => f e y))
    (hn : f e 0 ≠ 0) (p : ∃ y, y ≠ 0 ∧ 0 < f 0 y)
    (n : ∃ y, y ≠ 0 ∧ f 0 y < 0)
    (h : ∀ x y, rel (f x y+c*y) - rel (f x y) = b*y) : c = 0 := by
  rcases endpoint hc hn (h e) with v|v
  · obtain ⟨y,hy,g⟩ := p
    have r := h 0 y
    rw [v,zero_mul,rel_of_nonneg g.le,sub_eq_zero] at r
    have t := rel_strict_of_pos (g.trans_eq r.symm)
    exact (mul_eq_zero.mp (show c*y=0 by linarith only [r,t])).resolve_right hy
  · obtain ⟨y,hy,g⟩ := n
    have r := h 0 y
    rw [v,rel_of_nonpos g.le,sub_zero] at r
    have t : c*y = 0 := by
      rcases le_total (f 0 y+c*y) 0 with l|l
      · exact r.symm.trans (rel_of_nonpos l)
      rw [rel_of_nonneg l] at r
      linarith only [g,r]
    exact (mul_eq_zero.mp t).resolve_right hy

def origin (i : Arm) (p : Row) (x y : ℝ) := i.K x y - p.at2 x y + i.s*y/2

/-- A shift in the second coordinate cannot give a linear increment.
At a nonzero horizontal value its slope is an endpoint, whereas the two
vertical values together rule out either endpoint for a nonzero shift. -/
lemma shift (i : Arm) (p : Row) (hn : p.x ≠ 0) (hy : p.y = 0)
    (hk : i.K 0 1 = i.θ-1/2) {a b c : ℝ}
    (h : ∀ x y, i.s*(rel (origin i p x y + c*y) - rel (origin i p x y)) = a*x + b*y) :
    c = 0 := by
  have a0 : a=0 := by simpa using (h 1 0).symm
  have lin (x y : ℝ) : rel (origin i p x y + c*y) - rel (origin i p x y) = (b/i.s)*y := by
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff i.s_ne).mpr
    rw [mul_comm,h,a0,zero_mul,zero_add]
  obtain ⟨e,he⟩ : ∃ e, origin i p e 0 ≠ 0 := by
    by_contra! f
    have k : i.K (-1) 0 = i.K 1 0 := by simpa only [neg_zero] using i.even 1 0
    apply hn
    have u := f 1
    have v := f (-1)
    simp only [origin,Row.at2,k,mul_zero,mul_one,mul_neg,add_zero,zero_div] at u v
    linarith only [u,v]
  have hc : Continuous (fun y => origin i p e y) := by
    have g : Continuous (fun y => i.K e y) :=
      (show Continuous (fun z : ℝ × ℝ => i.K z.1 z.2) from i.cont).comp
        (continuous_const.prodMk continuous_id)
    unfold origin Row.at2
    fun_prop
  have k : i.K 0 (-1) = i.θ-1/2 := by simpa only [neg_zero,hk] using i.even 0 1
  have m : origin i p 0 1 = i.θ-1/2 + i.s/2 ∧ origin i p 0 (-1) = i.θ-1/2 - i.s/2 := by
    constructor
    · simp [origin,Row.at2,hk,hy]
    · simp [origin,Row.at2,k,hy,sub_eq_add_neg,neg_div]
  apply force hc he _ _ lin
  · rcases i.sign with s|s
    · exact ⟨1,one_ne_zero,by rw [m.1,s];linarith only [i.lo]⟩
    · exact ⟨-1,by norm_num,by rw [m.2,s];linarith only [i.lo]⟩
  · rcases i.sign with s|s
    · exact ⟨-1,by norm_num,by rw [m.2,s];linarith only [i.hi]⟩
    · exact ⟨1,one_ne_zero,by rw [m.1,s];linarith only [i.hi]⟩

end Gamma

end MaxFive.TwinDup
end
end

/- CaseSpareSlope -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.TwinDup

variable {D : Model} {u v w r : Site} {U V W R : Bi}

def SpareTarget (D : Model) (U V W R : Bi) :=
  ∀ x y, V x y + R x y - U x y - W x y = D.L x y

lemma SpareTarget.swap (h : SpareTarget D U V W R) :
    SpareTarget D.swap (sw U) (sw V) (sw W) (sw R) := by
  intro x y
  rw [← D.L_swap]
  exact h y x

lemma SpareTarget.gap (h : SpareTarget D U V W R) : Gap D U V W R :=
  fun x y => .inl (h x y)

lemma Quartet.balanced (q : Quartet D u v w r U V W R)
    (a : v.u.x=0 ∨ D.u.s=1) (e : ℝ) (he : CaseZero.UnitDir e) :
    D.u.pos v.u e 0 e + D.u.neg r.u e 0 e - D.u.pos u.u e 0 e - D.u.neg w.u e 0 e = 0 := by
  by_cases c : v.u.x = 0
  · have rw₁ : r.u.x = w.u.x := by rw [q.rx,q.wx0,c,sub_zero]
    simp only [Arm.pos,Arm.neg,Arm.center,Row.at2,rw₁,c,q.ux]
    ring
  have p := q.hv.u_nonneg.lt_of_ne (Ne.symm c)
  have s := a.resolve_left c
  obtain ⟨j,k⟩ := max_le_iff.mp (q.floor p).1
  have g : D.u.K (-1) 0 = D.u.θ - 1/2 := by
    simpa only [neg_zero,q.ku] using D.u.even 1 0
  rcases he with h|h
  · rw [h]
    simp only [Arm.pos,Arm.neg,Arm.center,Row.at2_x,q.wx0,q.rx,q.ux,q.ku,s]
    rw [rel_of_nonneg (by linarith only [D.u.lo,p] : 0 ≤ D.u.θ-1/2+v.u.x+1*1/2),
      rel_of_nonneg (by linarith only [k] : 0 ≤ D.u.θ-1/2+(D.u.b.x-v.u.x)-1*1/2),
      rel_of_nonneg (by linarith only [D.u.lo] : 0 ≤ D.u.θ-1/2+0+1*1/2),
      rel_of_nonneg (by linarith only [p,k] : 0 ≤ D.u.θ-1/2+D.u.b.x-1*1/2)]
    ring
  · rw [h]
    simp only [Arm.pos,Arm.neg,Arm.center,Row.at2,mul_zero,add_zero,mul_neg,mul_one,
      q.wx0,q.rx,q.ux,g,s]
    rw [rel_of_nonpos (by linarith only [D.u.hi,p] : D.u.θ-1/2+ -v.u.x+ -1/2 ≤ 0),
      rel_of_nonpos (by linarith only [j] : D.u.θ-1/2+ -(D.u.b.x-v.u.x)- -1/2 ≤ 0),
      rel_of_nonpos (by linarith only [D.u.hi] : D.u.θ-1/2+ -(0:ℝ)+ -1/2 ≤ 0),
      rel_of_nonpos (by linarith only [p,j] : D.u.θ-1/2+ -D.u.b.x- -1/2 ≤ 0)]
    ring

lemma Quartet.slope_sum (q : Quartet D u v w r U V W R) (tar : SpareTarget D U V W R)
    (a : v.u.x=0 ∨ D.u.s=1) (e : ℝ) (he : CaseZero.UnitDir e) :
    D.L e 0 = D.v.s * ((rel (D.v.center v.v e 0) + rel (D.v.center r.v e 0)) -
      (rel (D.v.center u.v e 0) + rel (D.v.center w.v e 0))) := by
  rw [← tar,q.joint,q.balanced a _ he]
  simp only [Arm.pos,Arm.neg,mul_zero,zero_div,add_zero,sub_zero]
  ring

lemma Quartet.slope (q : Quartet D u v w r U V W R) (tar : SpareTarget D U V W R)
    (a : v.u.x=0 ∨ D.u.s=1) : 0 < D.L 1 0 + D.L (-1) 0 := by
  have p : 0 < D.L 1 0 ∨ 0 < D.L (-1) 0 := by
    rcases CaseZero.axis_nonzero D with h|h
    · exact h
    rcases h with h|h
    · right;linarith only [CaseZero.axis_ge D,h]
    · left;linarith only [CaseZero.axis_ge D,h]
  have eq (e : ℝ) : D.v.center v.v e 0 + D.v.center r.v e 0 =
      D.v.center u.v e 0 + D.v.center w.v e 0 := by
    unfold Arm.center
    linarith only [q.hvr.v e 0,q.huw.v e 0]
  have speed : 0 < D.v.s * (|v.v.x-r.v.x| - |u.v.x-w.v.x|) := by
    obtain ⟨e,he,h⟩ : ∃ e, CaseZero.UnitDir e ∧ 0 < D.L e 0 := by
      rcases p with p|p
      · exact ⟨1,.inl rfl,p⟩
      · exact ⟨-1,.inr rfl,p⟩
    rw [q.slope_sum tar a _ he] at h
    have z := CaseZero.compare_pair (eq e) h
    unfold CaseZero.Speed at z
    rwa [CaseZero.unit_abs he,CaseZero.unit_abs he] at z
  have g (e : ℝ) (he : CaseZero.UnitDir e) : 0 ≤ D.L e 0 := by
    rw [q.slope_sum tar a _ he,mul_sub,mul_add,mul_add,sub_nonneg]
    apply CaseZero.order_pair (eq e)
    rw [CaseZero.unit_abs he,CaseZero.unit_abs he]
    exact speed.le
  rcases p with p|p
  · exact add_pos_of_pos_of_nonneg p (g _ (.inr rfl))
  · exact add_pos_of_nonneg_of_pos (g _ (.inl rfl)) p

end MaxFive.TwinDup
end
end

/- CaseSparePlus -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.TwinDup

variable {D : Model} {u v w r : Site} {U V W R : Bi}

lemma spare_dry_flat {z : Site} {M : Bi} (h : Fit D z M)
    (a : z.u.x=0) (b : z.u.y=0) (c : z.v.x=0) (d : z.v.y=0) : Dry D z := by
  intro x y
  have e : D.f z x y + D.f z (-x) (-y) = 0 := by
    simp only [h.rho,Arm.rho,Arm.center,D.u.even x y,D.v.even x y,abs_neg,Row.at2,
      a,b,c,d,zero_mul,add_zero]
    ring
  linarith only [e,D.f_nonneg z x y,D.f_nonneg z (-x) (-y)]

lemma spare_dry_opp {z p : Site} {M P : Bi} (h : Fit D z M) (k : Fit D p P)
    (dk : Dry D p) (a : z.u.x = -p.u.x) (b : z.u.y = -p.u.y)
    (c : z.v.x = -p.v.x) (d : z.v.y = -p.v.y) : Dry D z := by
  intro x y
  have e : D.f z x y + D.f p (-x) (-y) = 0 := by
    rw [h.rho,k.rho]
    simp only [Arm.rho,Arm.center,D.u.even x y,D.v.even x y,abs_neg,Row.at2,
      a,b,c,d,neg_mul,mul_neg]
    ring
  rw [dk,add_zero] at e
  exact e

namespace Quartet
variable (q : Quartet D u v w r 0 D.L 0 0)
include q

lemma plus_swap : Quartet D.swap u.swap v.swap w.swap r.swap 0 D.swap.L 0 0 := by
  rw [← D.L_swap]
  exact q.swap

lemma plus_changes : Changes u v := by
  apply q.changes
  intro x y
  left
  simp

lemma plus_c : v.u.x=0 := q.anti q.plus_changes rfl rfl

lemma plus_speed : 0 < D.v.s*(|v.v.x|-|u.v.x|) := by
  obtain ⟨a,b⟩ := q.straddle_le q.plus_changes q.plus_c
  have t : SpareTarget D 0 D.L 0 0 := by intro x y;simp
  have e := q.axis_zero q.plus_c
  simp only [Pi.zero_apply,add_zero,sub_zero,max_eq_right a,max_eq_right b] at e
  exact (q.slope t (.inl q.plus_c)).trans_eq e

lemma plus_s (e : u.v.x=0) : D.v.s = 1 := by
  rcases D.v.sign with h|h
  · exact h
  have t := q.plus_speed
  rw [e,h,abs_zero] at t
  linarith only [t,abs_nonneg v.v.x]

lemma plus_v (e : u.v.x ≠ 0) : v.v.x=0 := by
  by_contra f
  have l := q.opp_off q.plus_changes q.plus_c e f
  have b : 0 < D.u.s*(|v.u.y| - |u.u.y|) := q.plus_swap.plus_speed
  rw [l,abs_neg,sub_self,mul_zero] at b
  exact lt_irrefl _ b

lemma plus_u (ex : D.Exact) : u.v.x ≠ 0 := by
  intro e
  have d : u.u.y=0 := ((q.du.dry D).off_zero q.hu).mp e
  have t := q.plus_s e
  have s : D.u.s=1 := q.plus_swap.plus_s d
  have b := q.small_positive rfl ex s t
  have k := (q.straddle_le q.plus_changes q.plus_c).1
  rw [e,abs_zero] at k
  have m : radius D u.v.x = 0 := by
    rw [radius,e,abs_zero,max_eq_right k]
  have h : charge D D.u.b.x = 0 := by
    rw [charge,b,s,zero_sub,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<1/2),
      max_eq_right q.ku_small.le,sub_self,mul_zero]
  have g := q.sum_w rfl rfl
  rw [h,t,m,sub_zero,one_mul,zero_add,q.wv,e,sub_zero] at g
  have z : D.v.b.x = 0 :=
    abs_eq_zero.mp (le_antisymm ((radius_ge_abs _ _).trans_eq g) (abs_nonneg _))
  exact D.free (by rw [Row.det,b,z,zero_mul,mul_zero,sub_zero])

theorem spare_plus (ex : D.Exact) : False := by
  have b : v.u.y = 0 := q.plus_swap.plus_v (q.plus_swap.plus_u ex.swap)
  have c := q.plus_v (q.plus_u ex)
  have d : v.v.y = 0 := q.plus_swap.plus_c
  exact dry_gap q.hv q.hu (spare_dry_flat q.hv q.plus_c b c d) (q.du.dry D)

end Quartet

end MaxFive.TwinDup
end
end

/- CaseGammaTail -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.TwinDup

namespace Quartet

variable {D : Model} {u v w r : Site} (q : Quartet D u v w r 0 0 D.L 0)
include q

private lemma second_zero (a : v.u.x = 0) (b : v.v.x = -u.v.x)
    (d : v.u.y = -u.u.y) (hn : u.v.x ≠ 0) : v.v.y = 0 := by
  have uy : u.v.y = 0 := q.swap.ux
  apply Gamma.shift D.v u.v hn uy ((q.du.dry D).vk q.hu)
    (a := -(u.r.x + v.r.x + D.am.x + D.ap.x)) (b := -(u.r.y + v.r.y + D.am.y + D.ap.y))
  intro x y
  have p := q.hv.plus x y
  have n := q.hu.minus (-x) (-y)
  have f : D.u.pos v.u x y x = D.u.neg u.u (-x) (-y) (-x) := by
    simp only [Arm.pos,Arm.neg,Arm.center,Row.at2,a,d,q.ux,D.u.even x y]
    ring_nf
  have g : D.v.pos v.v x y y =
      D.v.s * rel (Gamma.origin D.v u.v x y + v.v.y*y) := by
    simp only [Arm.pos,Arm.center,Gamma.origin,Row.at2,b,uy]
    ring_nf
  have k : D.v.neg u.v (-x) (-y) (-y) = D.v.s * rel (Gamma.origin D.v u.v x y) := by
    rw [Arm.neg,Arm.center,D.v.even x y,Row.at2_neg,Gamma.origin]
    ring_nf
  rw [D.A_zero q.tv,f,g] at p
  rw [D.B_zero q.du.2,D.h_even x y,Row.at2_neg,Row.at2_neg,k] at n
  simp only [Pi.zero_apply,Row.at2] at p n
  linear_combination n - p

private lemma dry_tail (a : v.u.x = 0) : Dry D v := by
  have chg : Changes u v := by
    apply q.changes
    intro x y
    right
    simp
  obtain ⟨b,d⟩ := q.flip_off chg a rfl rfl
  have hn : u.v.x ≠ 0 := by
    intro e
    apply chg.cross (a.trans q.ux.symm)
    rw [b,e,neg_zero]
  exact spare_dry_opp q.hv q.hu (q.du.dry D) (by rw [q.ux,a,neg_zero]) d b
    (by rw [q.second_zero a b d hn,(q.du.dry D).vy q.hu,neg_zero])

private lemma first_pos (ex : D.Exact) : 0 < v.u.x := by
  rcases q.hv.u_nonneg.eq_or_lt with a|a
  · exact (case_zero_dry_pair ex q.hv q.hu q.hr q.hw q.hvr q.huw (q.dry_tail a.symm)
      (q.du.dry D) q.tr q.tw (.inl q.nr) (.inl q.nv)).elim
  exact a

/-- A zero on either axis forces both to vanish and makes the other site dry. -/
theorem tail_pos (ex : D.Exact) : 0 < v.u.x ∧ 0 < v.v.y := by
  have t : Quartet D.swap u.swap v.swap w.swap r.swap 0 0 D.swap.L 0 := by
    rw [← D.L_swap]
    exact q.swap
  exact ⟨q.first_pos ex,t.first_pos ex.swap⟩

end Quartet

end MaxFive.TwinDup
end
end

/- CaseSeamJoin -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.TwinDup.Junction

variable {D : Model} {u v : Site} (h : Junction D u v (-1))

private lemma straight {a b k : ℝ} (i : Arm) (s : i.s = 1)
    (l : max i.θ (1-i.θ) ≤ b-a) (e : |k-(i.θ-1/2)| ≤ a/2) :
    swing i (-1) k b (a/2) 1 = b-a-1 ∧ swing i (-1) k (-b) (-(a/2)) (-1) = 0 := by
  obtain ⟨e₁,e₂⟩ := abs_le.mp e
  obtain ⟨l₁,l₂⟩ := max_le_iff.mp l
  simp only [swing,s,one_mul,mul_one]
  constructor
  · rw [rel_of_nonneg (show 0 ≤ k+(b-a/2)+ -1/2 by linarith only [e₁,l₂]),
      rel_of_nonneg (show 0 ≤ k+a/2+1/2 by linarith only [e₁,i.lo])]
    ring
  rw [rel_of_nonpos (show k+(-b- -(a/2))+ -1 * -1/2 ≤ 0 by linarith only [e₂,l₁]),
    rel_of_nonpos (show k+ -(a/2)+ -1/2 ≤ 0 by linarith only [e₂,i.hi]),sub_zero]

private lemma folded (i : Arm) (s : i.s = -1) (k a b : ℝ) :
    swing i (-1) k b a 0 = rel (k+a)-rel (k+(b-a)) := by
  simp only [swing,s,mul_zero,zero_div,add_zero,neg_one_mul]
  ring

include h

/-- The shifted threshold at the opposite corner must be zero. -/
theorem join (su : D.u.s = 1) (sv : D.v.s = -1) (ux : u.u.x = 0)
    (hi : max D.u.θ (1-D.u.θ) ≤ D.u.b.x-v.u.x)
    (pl : 0 < D.L 1 0) (pr : 0 < D.L (-1) 0) :
    2*D.v.b.x = u.v.x + v.v.x := by
  let a := (u.v.x + v.v.x)/2
  let b := D.v.b.x-a
  have k (r : ℝ) := straight D.u su hi (by
    simpa only [ux,zero_add] using h.axis r : |h.J r 1 0-(D.u.θ-1/2)| ≤ v.u.x/2)
  have e : b = 0 := by
    apply touch (a := a) (c := h.C 1 0 + (D.u.b.x-v.u.x-1)) (d := h.C (-1) 0)
      pl pr (h.cv.line 1 0).continuousAt
    · refine Eventually.of_forall fun r => ?_
      have p := h.rise r 1 0
      rw [Row.at2_x,Row.at2_x,mid_x,mid_x,ux,zero_add,(k r).1,folded D.v sv] at p
      exact p
    refine Eventually.of_forall fun r => ?_
    have q := h.rise (-r) (-1) (-0)
    rw [h.eu,h.ev,Row.at2_neg,Row.at2_neg,mid_neg,mid_neg,Row.at2_x,Row.at2_x,
      mid_x,mid_x,neg_zero,ux,zero_add,(k r).2,add_zero,folded D.v sv,
      show -D.v.b.x - -((u.v.x+v.v.x)/2) = -b by unfold b a;ring] at q
    simpa only [sub_eq_add_neg] using q
  unfold b a at e
  linarith only [e]

end MaxFive.TwinDup.Junction
end
end

