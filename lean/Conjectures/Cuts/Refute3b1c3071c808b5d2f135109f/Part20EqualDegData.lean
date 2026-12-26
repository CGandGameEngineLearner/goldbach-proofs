import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part03Jet
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part05HorizonPosAxis
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part10RectNegativeSamples
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part12EndJoinPairs
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part17CaseFrameModel
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part19EqualGermLine

/- EqualDegData -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.Deg


section Coords
variable {o : OddData} (C : Chart o)

def atC (i : Fin 5) : Form X := LinearMap.proj (C.π i)
def tau : Form X := atC C 0 + atC C 1 - atC C 2 - atC C 3
def offset : Form X := atC C 4 - atC C 0
def base (x : X) := x (C.π 0) + rel (x (C.π 2) - x (C.π 0)) +
  rel (x (C.π 3) - x (C.π 0))

lemma tau_apply (x : X) : tau C x = x (C.π 0) + x (C.π 1) - x (C.π 2) - x (C.π 3) := rfl
lemma offset_apply (x : X) : offset C x = x (C.π 4) - x (C.π 0) := rfl

lemma tau_x (c d s t z : ℝ) : tau C (C.x c d s t z) = 4*d := by
  rw [tau_apply,C.x0,C.x1,C.x2,C.x3]
  ring

lemma offset_x (ha : C.α=1) (c d s t z : ℝ) : offset C (C.x c d s t z) = z-d := by
  rw [offset_apply,C.x4,C.x0,ha,C.beta_zero ha]
  ring

lemma base_sh : Shallow (base C) :=
  ((Shallow.lin (atC C 0)).add (Shallow.hinge (atC C 2 - atC C 0))).add
    (Shallow.hinge (atC C 3 - atC C 0))

end Coords

structure Block (m : Twin) (k l : ℝ) (C : Chart m.oddData) : Prop where
  h : m.EqPair k l
  ha : C.α = 1
  hz : m.u.w C.Z = 0
  bu : 0 ≤ m.u.b C.Z
  bv : 0 ≤ m.v.b C.Z
  w : ∀ x : X, m.u.w x = (m.u.w C.D/4)*tau C x
  ne : m.u.w C.D ≠ 0
  mass : m.u.s*m.u.b C.Z + m.v.s*m.v.b C.Z = 1
  ub : ∀ x : X, tau C x = 0 → m.u.b x = offset C x * m.u.b C.Z
  vb : ∀ x : X, tau C x = 0 → m.v.b x = offset C x * m.v.b C.Z
  ls : ∀ x : X, tau C x = 0 → m.LS x = x (C.π 2) + x (C.π 3) + offset C x
  same : ∀ x y : X, tau C x = tau C y → offset C x = offset C y →
    m.Ap x - base C x = m.Ap y - base C y
  flat : ∀ x : X, tau C x = 0 → m.Ap x = base C x
  nearS : ∀ x : X, tau C x = 0 → (∀ i : Fin 5, i ≠ C.π 4 → x i < x (C.π 4)) →
    ∃ a b : ℝ, ∀ᶠ y in 𝓝 x, m.S y = y (C.π 4) + a*tau C y + b*|tau C y|
  nearA : ∀ x : X, tau C x = 0 → offset C x < 0 →
    ∃ a b : ℝ, ∀ᶠ y in 𝓝 x, m.Ap y = base C y + a*tau C y + b*|tau C y|

variable {m : Twin} {k l : ℝ} {C : Chart m.oddData}

lemma Block.w_zero (q : Block m k l C) {x : X} (hx : tau C x = 0) :
    m.u.w x = 0 := by rw [q.w,hx,mul_zero]

end MaxFive.Twin.Deg
end
end

/- EqualDegChart -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.Deg


structure Directed (m : Twin) (k l : ℝ) (C : Chart m.oddData) : Prop where
  h : m.EqPair k l
  hz : m.u.w C.Z=0
  bu : 0 ≤ m.u.b C.Z
  bv : 0 ≤ m.v.b C.Z

variable {m : Twin} {k l : ℝ} {C : Chart m.oddData}

def swapC (C : Chart m.oddData) : Chart m.swap.oddData where
  π := C.π
  α := C.α
  β := C.β
  beta_nonneg := C.beta_nonneg
  beta_le_alpha := C.beta_le_alpha
  sum_le := C.sum_le
  mem x := by
    rw [← C.mem x,m.swap.V_iff_b,m.V_iff_b]
    exact and_comm

lemma Directed.swap (q : Directed m k l C) : Directed m.swap l k (swapC C) :=
  ⟨q.h.swap,q.h.vzero q.hz,q.bv,q.bu⟩

lemma ref_z {o : OddData} (C : Chart o) : C.Z = e5 (C.π 4) := by
  apply C.ext <;> simp [Chart.Z,Chart.x,Chart.raw,e5]

lemma sign_pair (h : m.EqPair k l) (hz : m.u.w C.Z=0) :
    (0 ≤ m.u.b C.Z ∧ 0 ≤ m.v.b C.Z) ∨ (m.u.b C.Z ≤ 0 ∧ m.v.b C.Z ≤ 0) := by
  have eq : k*m.u.b C.Z = l*m.v.b C.Z := sub_eq_zero.mp ((h.dec _).symm.trans hz)
  have ep : (k+l)*(m.u.b C.Z*m.v.b C.Z) = l*(m.v.b C.Z)^2 + k*(m.u.b C.Z)^2 := by
    linear_combination (m.v.b C.Z-m.u.b C.Z)*eq
  have hx : 0 ≤ (k+l)*(m.u.b C.Z*m.v.b C.Z) := by
    rw [ep]
    exact add_nonneg (mul_nonneg h.kv (sq_nonneg _)) (mul_nonneg h.ku (sq_nonneg _))
  exact mul_nonneg_iff.mp (nonneg_of_mul_nonneg_right hx h.pos)

namespace Directed
variable (q : Directed m k l C)
include q

lemma w_x (c d s t z : ℝ) : m.u.w (C.x c d s t z) = d*m.u.w C.D := by
  have h : m.u.w (C.x c 0 s t 0) = 0 := q.h.V_le (C.x_kernel c s t)
  rw [C.x_decomp,map_add,map_add,h,zero_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    q.hz,mul_zero,add_zero]

lemma w (x : X) : m.u.w x = (m.u.w C.D/4)*tau C x := by
  obtain ⟨c,d,s,t,z,rfl⟩ := C.x_surjective x
  rw [q.w_x,tau_x]
  ring

lemma ne : m.u.w C.D ≠ 0 := by
  intro e
  apply q.h.ne
  exact LinearMap.ext fun x => by rw [q.w,e,zero_div,zero_mul];rfl

lemma w_zero (c s t z : ℝ) : m.u.w (C.x c 0 s t z) = 0 := by rw [q.w_x,zero_mul]

lemma w_tau {x : X} (ht : tau C x=0) : m.u.w x=0 := by rw [q.w,ht,mul_zero]

lemma w_axis : m.u.w (e5 (C.π 0)) ≠ 0 := by
  rw [q.w,tau_apply]
  simp [e5,q.ne]

lemma ub_x (c s t z : ℝ) : m.u.b (C.x c 0 s t z) = z * m.u.b C.Z := by
  have g := ((m.V_iff_b _).mp (C.x_kernel c s t)).1
  rw [C.x_decomp,map_add,map_add,g,zero_smul,map_zero,add_zero,zero_add,map_smul,smul_eq_mul]

lemma vb_x (c s t z : ℝ) : m.v.b (C.x c 0 s t z) = z * m.v.b C.Z :=
  q.swap.ub_x c s t z

lemma ub (ha : C.α=1) (x : X) (ht : tau C x = 0) : m.u.b x = offset C x * m.u.b C.Z := by
  obtain ⟨c,d,s,t,z,rfl⟩ := C.x_surjective x
  rw [tau_x] at ht
  rw [show d=0 by linarith only [ht],q.ub_x,offset_x C ha,sub_zero]

lemma vb (ha : C.α=1) (x : X) (ht : tau C x = 0) : m.v.b x = offset C x * m.v.b C.Z :=
  q.swap.ub ha x ht

lemma pos_b (c s t : ℝ) {z : ℝ} (p : 0 ≤ z) :
    0 ≤ m.u.b (C.x c 0 s t z) ∧ 0 ≤ m.v.b (C.x c 0 s t z) := by
  rw [q.ub_x,q.vb_x]
  exact ⟨mul_nonneg p q.bu,mul_nonneg p q.bv⟩

lemma crease (c s t z : ℝ) :
    m.LS (C.x c 0 s t z) = 2*c + z*m.LS C.Z := by
  have e : m.L (C.x c 0 s t z) = 2*c+0*m.L C.D+z*m.L C.Z := C.L_x c 0 s t z
  rw [m.LS_apply,q.ub_x,q.vb_x,e,m.LS_apply]
  ring

lemma pos_on (ha : C.α=1) (hla : m.L C.Z=0) (x : X) (ht : tau C x = 0)
    (hi : ∀ i : Fin 5, i ≠ C.π 4 → x i < x (C.π 4)) :
    0 < m.u.g x ∨ 0 < m.v.g x := by
  have ht' : 0 < offset C x := by
    rw [offset_apply]
    exact sub_pos.mpr (hi _ (by simp))
  apply q.h.force_pos (q.w_tau ht) ((q.ub ha x ht).symm ▸ mul_nonneg ht'.le q.bu)
    ((q.vb ha x ht).symm ▸ mul_nonneg ht'.le q.bv)
  have L : m.L x = x (C.π 2) + x (C.π 3) := by
    obtain ⟨c,d,s,t,z,rfl⟩ := C.x_surjective x
    rw [tau_x] at ht
    have e : m.L (C.x c d s t z) = 2*c+d*m.L C.D+z*m.L C.Z := C.L_x c d s t z
    rw [e,hla,C.x2,C.x3,show d=0 by linarith only [ht]]
    ring
  have a := hi (C.π 0) (by simp)
  have b := hi (C.π 1) (by simp)
  have r := hi (C.π 2) (by simp)
  have s := hi (C.π 3) (by simp)
  have g := peak5_ge x (C.π 4)
  obtain ⟨j,e⟩ := peak5_at (-x)
  obtain ⟨i,rfl⟩ := C.π.surjective j
  rw [tau_apply] at ht
  rw [Pi.neg_apply] at e
  apply ne_of_gt
  rw [e,L]
  have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by fin_cases i <;> simp
  rcases cases with rfl|rfl|rfl|rfl|rfl <;> linarith only [a,b,r,s,g,ht]

end Directed

end MaxFive.Twin.Deg
end
end

/- EqualDegSide -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.Deg


def OnSide (w : Form X) (x : X) (P : X → Prop) :=
  (∀ᶠ y in 𝓝 x, 0 < w y → P y) ∨ (∀ᶠ y in 𝓝 x, w y < 0 → P y)

lemma near_ray (x y : X) : Tendsto (fun t : ℝ => x+t • y) (𝓝[>] 0) (𝓝 x) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  simpa using (tendsto_const_nhds (x:=x)).add (ht.smul_const y)

lemma tiny_pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin

variable {x y : X} {w : Form X} {P Q : X → Prop}

lemma OnSide.move (h : OnSide w x P) (hx : w x = 0) {l : Form X} (v : X)
    (hl : l v = 0) (hv : w v ≠ 0) (p : ∀ᶠ y in 𝓝 x, Q y) :
    ∃ y, l y = l x ∧ Q y ∧ ∀ᶠ z in 𝓝 y, P z := by
  have g (a : Form X) (ha : a x=0) (hn : a v ≠ 0) (s : ∀ᶠ y in 𝓝 x, 0 < a y → P y) :
      ∃ y, l y = l x ∧ Q y ∧ ∀ᶠ z in 𝓝 y, P z := by
    obtain ⟨u,hu,ku⟩ : ∃ u : X, 0 < a u ∧ l u = 0 := by
      rcases hn.lt_or_gt with e|e
      · exact ⟨-v,by rw [map_neg];exact neg_pos.mpr e,by rw [map_neg,hl,neg_zero]⟩
      · exact ⟨v,e,hl⟩
    obtain ⟨t,ht,a₁,a₂⟩ := (tiny_pos.and ((near_ray x u).eventually (p.and s.eventually_nhds))).exists
    have he : 0 < a (x+t • u) := by
      rw [map_add,ha,zero_add,map_smul,smul_eq_mul]
      exact mul_pos ht hu
    refine ⟨x+t • u,by rw [map_add,map_smul,ku,smul_zero,add_zero],a₁,?_⟩
    filter_upwards [a₂,a.continuous_of_finiteDimensional.continuousAt.eventually_const_lt he]
      with z hp hz
    exact hp hz
  rcases h with h|h
  · exact g w hx hv h
  exact g (-w) (by simp [hx]) (neg_ne_zero.mpr hv)
    (by simpa only [LinearMap.neg_apply,neg_pos] using h)

lemma OnSide.refine (h : OnSide w x P) (s : ∀ᶠ y in 𝓝 x, P y → Q y) : OnSide w x Q := by
  rcases h with h|h
  · exact .inl ((h.and s).mono fun _ h => h.2 ∘ h.1)
  · exact .inr ((h.and s).mono fun _ h => h.2 ∘ h.1)

lemma OnSide.fold {f : X → ℝ} (h : OnSide w x (fun y => f y = 0)) (hf : Shallow f)
    (hw : w ≠ 0) (hx : w x = 0) (hz : f x = 0) :
    ∃ a b : ℝ, ∀ᶠ y in 𝓝 x, f y = a*w y + b*|w y| := by
  obtain ⟨g,hg,sg⟩ := hf.jet x
  have hit (q : Form X) (ne : q ≠ 0) (e : q x = 0)
      (h : ∀ᶠ y in 𝓝 x, q y < 0 → f y=0) :
      ∃ a : ℝ, ∀ᶠ y in 𝓝 x, f y = a*rel (q y) := by
    have zero (y : X) (l : q y < 0) : g y = 0 := by
      obtain ⟨t,ht,fe,ge⟩ := (tiny_pos.and (((near_ray x y).eventually h).and (hg y))).exists
      have b : q (x + t • y) < 0 := by
        rw [map_add,e,zero_add,map_smul,smul_eq_mul]
        exact mul_neg_of_pos_of_neg ht l
      rw [fe b,hz,zero_add] at ge
      exact (mul_eq_zero.mp ge.symm).resolve_left ht.ne'
    obtain ⟨a,he⟩ := sg.hinge_of_halfspace q ne zero
    refine ⟨a,?_⟩
    filter_upwards [hf.jet_local hg] with y h
    rw [h,hz,he,map_sub,e,sub_zero,zero_add]
  rcases h with h|h
  · obtain ⟨a,e⟩ := hit (-w) (neg_ne_zero.mpr hw) (by simp [hx])
      (by simpa only [LinearMap.neg_apply,neg_lt_zero] using h)
    refine ⟨-a/2,a/2,?_⟩
    filter_upwards [e] with y hy
    rw [hy,rel_abs,LinearMap.neg_apply,abs_neg]
    ring
  · obtain ⟨a,e⟩ := hit w hw hx h
    refine ⟨a/2,a/2,?_⟩
    filter_upwards [e] with y hy
    rw [hy,rel_abs]
    ring

lemma peak_tie {i j : Fin 5} (e : x i = x j)
    (s : ∀ r, r≠i → r≠j → x r < x i) :
    ∀ᶠ y in 𝓝 x, peak5 y = max (y i) (y j) := by
  filter_upwards [winners_near x] with y h
  obtain ⟨r,u⟩ := peak5_at y
  have v : x r = peak5 x := mem_winners.mp (h (mem_winners.mpr u.symm))
  apply le_antisymm _ (max_le (peak5_ge y _) (peak5_ge y _))
  by_cases k : r=i
  · rw [u,k];exact le_max_left _ _
  by_cases l : r=j
  · rw [u,l];exact le_max_right _ _
  exact False.elim ((s r k l).not_ge ((peak5_ge x i).trans_eq v.symm))

lemma peak_single {i : Fin 5} (s : ∀ r, r≠i → x r < x i) :
    ∀ᶠ y in 𝓝 x, peak5 y = y i := by
  simpa only [max_self] using peak_tie (show x i = x i from rfl) (fun r a _ => s r a)

private lemma hit_wall {F : X → ℝ} {i j : Fin 5} (ij : i≠j) (t : x i=x j)
    (e : ∀ᶠ z in 𝓝 x, F z = max (z i) (z j)) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, Four.kink F x (e5 i) a = a := by
  filter_upwards [tiny_pos,(near_ray x (e5 i)).eventually e,(near_ray x (-e5 i)).eventually e]
    with a ha p n
  rw [Four.kink,neg_smul,← smul_neg,p,n,e.self_of_nhds]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,e5_same,e5_other ij.symm,Pi.neg_apply,
    neg_zero,mul_one,mul_zero,add_zero,t,max_self,mul_neg]
  rw [max_eq_left (by linarith only [ha] : x j ≤ x j + a),
    max_eq_right (by linarith only [ha] : x j + -a ≤ x j)]
  ring

private lemma miss_wall {F : X → ℝ} {i : Fin 5} (t : x i < peak5 x)
    (e : ∀ᶠ z in 𝓝 x, peak5 z = F z) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, Four.kink F x (e5 i) a = 0 := by
  have d (p : X) (r : ∀ j, j ≠ i → p j = 0) : peakJet x p = 0 := by
    obtain ⟨j,h,k⟩ := peakJet_at x p
    exact k.trans (r j (fun a => t.ne (a ▸ h)))
  have g := Jet.peak5 x
  filter_upwards [(near_ray x (e5 i)).eventually e,(near_ray x (-e5 i)).eventually e,
    g (e5 i),g (-e5 i)] with a p n u v
  rw [Four.kink,neg_smul,← smul_neg,← p,← n,← e.self_of_nhds,u,v,
    d _ (fun _ h => e5_other h),d _ (fun _ h => by rw [Pi.neg_apply,e5_other h,neg_zero])]
  ring

theorem wall_conflict {F : X → ℝ} {i j : Fin 5} (hf : Shallow F)
    (ij : i ≠ j) (tx : x i = x j) (ty : y i = y j)
    (a : ∀ᶠ z in 𝓝 x, F z = max (z i) (z j)) (b : ∀ᶠ z in 𝓝 y, peak5 z = F z)
    (c : y i < peak5 y) : False := by
  have miss : ∀ᶠ z in 𝓝 y, z i < peak5 z := by
    obtain ⟨r,hr⟩ := peak5_at y
    rw [hr] at c
    filter_upwards [(continuous_apply i).continuousAt.eventually_lt
      (continuous_apply r).continuousAt c] with z h
    exact h.trans_le (peak5_ge z r)
  obtain ⟨s,ex,ha,hb,hc⟩ := ((Four.kink_exchange hf x y (e5 i)).and
    (((near_ray x y).eventually a.eventually_nhds).and
      ((near_ray y x).eventually (b.eventually_nhds.and miss)))).exists
  have ht : (x+s • y) i = (x+s • y) j := by
    simp only [Pi.add_apply,Pi.smul_apply,tx,ty]
  obtain ⟨r,hr,h,g,f⟩ := (tiny_pos.and (ex.and
    ((hit_wall ij ht ha).and (miss_wall hc hb)))).exists
  exact hr.ne' (g.symm.trans (h.trans f))

theorem side_conflict {F : X → ℝ} {i j : Fin 5} (hf : Shallow F)
    (ij : i≠j) (wx : w x=0) (wy : w y=0)
    (v : X) (nv : w v≠0) (tv : v i=v j)
    (tx : x i=x j) (ty : y i=y j)
    (win : ∀ r, r≠i → r≠j → x r < x i) (loss : y i < peak5 y)
    (hx : OnSide w x (fun z => peak5 z = F z))
    (hy : OnSide w y (fun z => peak5 z = F z)) : False := by
  let l : Form X := (LinearMap.proj i : Form X) - (LinearMap.proj j : Form X)
  have v₀ : l v=0 := sub_eq_zero.mpr tv
  obtain ⟨p,pe,ph,pg⟩ := hx.move wx v v₀ nv (peak_tie tx win).eventually_nhds
  have miss : ∀ᶠ z in 𝓝 y, z i < peak5 z := by
    obtain ⟨r,hr⟩ := peak5_at y
    rw [hr] at loss
    filter_upwards [(continuous_apply i).continuousAt.eventually_lt
      (continuous_apply r).continuousAt loss] with z h
    exact h.trans_le (peak5_ge z r)
  obtain ⟨q,qe,qh,qg⟩ := hy.move wy v v₀ nv miss
  have e : p i=p j := sub_eq_zero.mp (pe.trans (sub_eq_zero.mpr tx))
  have f : q i=q j := sub_eq_zero.mp (qe.trans (sub_eq_zero.mpr ty))
  exact wall_conflict hf ij e f ((pg.and ph).mono fun _ h => h.1.symm.trans h.2) qg qh

end MaxFive.Twin.Deg
end
end

/- EqualDegRay -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.Deg


section Rays
variable {o : OddData} (C : Chart o)

def ray (a z : ℝ) := C.x 0 0 (-a) a z
def height (a z : ℝ) := z + C.α*(-a) + C.β*a

lemma ray0 (a z : ℝ) : ray C a z (C.π 0) = -a := by simp [ray,C.x0]
lemma ray1 (a z : ℝ) : ray C a z (C.π 1) = a := by simp [ray,C.x1]
lemma ray2 (a z : ℝ) : ray C a z (C.π 2) = a := by simp [ray,C.x2]
lemma ray3 (a z : ℝ) : ray C a z (C.π 3) = -a := by simp [ray,C.x3]
lemma ray4 (a z : ℝ) : ray C a z (C.π 4) = height C a z := by simp [ray,height,C.x4]
lemma ray_peak (a z : ℝ) : peak5 (ray C a z) = max |a| (height C a z) := by
  simp [ray,height,C.peak_x]

lemma ray_peak_neg (a z : ℝ) : peak5 (-ray C a z) = max |a| (-(height C a z)) := by
  rw [ray,C.peak_neg_x]
  simp only [abs_neg,zero_add,neg_zero,max_self,height]
  congr 1
  ring

lemma ray_high {a : ℝ} (p : 0 < a) (b : a < 1/2) :
    a < height C a 1 ∧
    peak5 (ray C a 1) - peak5 (-ray C a 1) = height C a 1 - a := by
  have g : a < height C a 1 := by
    unfold height
    linarith only [mul_le_mul_of_nonneg_right C.alpha_le_one p.le,
      mul_nonneg C.beta_nonneg p.le,b]
  rw [ray_peak,ray_peak_neg,abs_of_pos p,max_eq_right g.le,max_eq_left
    (by linarith only [p,g] : -(height C a 1) ≤ a)]
  exact ⟨g,rfl⟩

lemma ray_avoid (t : ℝ) : ∃ a : ℝ, a < height C a 1 ∧
    peak5 (ray C a 1) - peak5 (-ray C a 1) ≠ t := by
  obtain ⟨a,b⟩ := ray_high C (a:=1/4) (by norm_num) (by norm_num)
  obtain ⟨c,d⟩ := ray_high C (a:=1/8) (by norm_num) (by norm_num)
  by_contra! h
  have f := b.symm.trans (h _ a)
  have g := d.symm.trans (h _ c)
  unfold height at f g
  linarith only [f,g,C.beta_le_alpha]

lemma ray_large : height C 2 1 < 2 ∧
    peak5 (ray C 2 1) - peak5 (-ray C 2 1) = 0 := by
  have a : height C 2 1 < 2 := by unfold height;linarith only [C.beta_le_alpha]
  have b : -(height C 2 1) ≤ 2 := by
    unfold height
    linarith only [C.alpha_le_one,C.beta_nonneg]
  refine ⟨a,?_⟩
  rw [ray_peak,ray_peak_neg,abs_of_pos (by norm_num : (0:ℝ)<2),
    max_eq_left a.le,max_eq_left b,sub_self]

lemma ray_below (ha : C.α < 1) {a : ℝ} (p : a=1 ∨ a= -1) :
    height C a (-3) < 1 ∧
    peak5 (ray C a (-3)) - peak5 (-ray C a (-3)) ≠ -3 := by
  have f : height C a (-3) < -1 ∧ -4 < height C a (-3) := by
    unfold height
    rcases p with rfl|rfl <;> constructor <;>
      linarith only [ha,C.beta_le_alpha,C.beta_nonneg]
  have g : |a|=1 := by rcases p with rfl|rfl <;> norm_num
  refine ⟨by linarith only [f.1],?_⟩
  rw [ray_peak,ray_peak_neg,g,max_eq_left (by linarith only [f.1] : height C a (-3) ≤ 1),
    max_eq_right (by linarith only [f.1] : 1 ≤ -(height C a (-3)))]
  linarith only [f.2]

lemma ray_win {a z : ℝ} (p : 0 < a) (g : height C a z < a) (r : Fin 5)
    (nr : r ≠ C.π 1) (mr : r ≠ C.π 2) : ray C a z r < ray C a z (C.π 1) := by
  rw [ray1]
  obtain ⟨i,rfl⟩ := C.π.surjective r
  have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by fin_cases i <;> simp
  rcases cases with rfl|rfl|rfl|rfl|rfl
  · rw [ray0];linarith only [p]
  · exact (nr rfl).elim
  · exact (mr rfl).elim
  · rw [ray3];linarith only [p]
  · rw [ray4];exact g

theorem ray_conflict {w : Form X} {F : X → ℝ} (h : Shallow F) (n : w (e5 (C.π 0)) ≠ 0)
    {a z b t : ℝ} (wa : w (ray C a z)=0) (wb : w (ray C b t)=0)
    (sa : OnSide w (ray C a z) (fun x => peak5 x = F x))
    (sb : OnSide w (ray C b t) (fun x => peak5 x = F x))
    (p : 0 < a) (g : height C a z < a) (l : b < peak5 (ray C b t)) : False :=
  side_conflict (i:=C.π 1) (j:=C.π 2) h (by simp) wa wb _ n
    (by rw [e5_other (by simp),e5_other (by simp)]) (by rw [ray1,ray2]) (by rw [ray1,ray2])
    (ray_win C p g) (by rwa [ray1]) sa sb

end Rays

end MaxFive.Twin.Deg
end
end

/- EqualDegCrease -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.Deg

variable {m : Twin} {k l : ℝ} {C : Chart m.oddData}

namespace Directed
variable (q : Directed m k l C)
include q

lemma ls_z : m.LS C.Z=1 := by
  have n : m.u.g (-C.Z)=0 ∧ m.v.g (-C.Z)=0 := by
    rw [ref_z]
    exact q.h.neg_e_zero (by rw [← ref_z];exact q.hz)
  have u : 0 ≤ m.u.g C.Z := by linarith only [q.bu,q.h.b_on q.hz,n.1]
  have v : 0 ≤ m.v.g C.Z := by linarith only [q.bv,q.h.b_on' q.hz,n.2]
  have h := q.h.peak_nonneg q.hz u v
  have g := q.h.peak_nonneg (x:=-C.Z) (by rw [map_neg,q.hz,neg_zero]) n.1.ge n.2.ge
  rw [← q.h.oddS,← h,← g,Chart.Z,C.peak_x,C.peak_neg_x]
  norm_num

lemma ls_x (c s t z : ℝ) : m.LS (C.x c 0 s t z) = 2*c+z := by
  rw [q.crease,q.ls_z,mul_one]

lemma ls (ha : C.α=1) (x : X) (e : tau C x=0) :
    m.LS x = x (C.π 2) + x (C.π 3) + offset C x := by
  obtain ⟨c,d,s,t,z,rfl⟩ := C.x_surjective x
  rw [tau_x] at e
  rw [show d=0 by linarith only [e],q.ls_x,C.x2,C.x3,offset_x C ha]
  ring

lemma neg_active (c s t z : ℝ) (n : z ≤ 0)
    (f : peak5 (C.x c 0 s t z) - peak5 (-C.x c 0 s t z) ≠ 2*c+z) :
    m.u.g (C.x c 0 s t z)<0 ∨ m.v.g (C.x c 0 s t z)<0 := by
  have h := q.h.force_neg (x:= -C.x c 0 s t z) (by rw [map_neg,q.w_zero,neg_zero])
    (by rw [map_neg,q.ub_x]; exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg n q.bu))
    (by rw [map_neg,q.vb_x]; exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg n q.bv))
    (by rw [neg_neg,map_neg,q.ls_x];intro h;apply f;linarith only [h])
  rw [neg_neg] at h
  exact h

lemma ha : C.α=1 := by
  by_contra h
  have p := C.alpha_le_one.lt_of_ne h
  have minus (a : ℝ) (ha : a=1 ∨ a= -1) :
      OnSide m.u.w (ray C a (-3)) (fun y => peak5 y = m.Ap y) := by
    have e := (ray_below C p ha).2
    exact q.h.neg_side (q.w_zero _ _ _ _) (q.neg_active 0 (-a) a (-3) (by norm_num)
      (by simpa only [ray,mul_zero,zero_add] using e))
  have loss : -1 < peak5 (ray C (-1) (-3)) := by
    rw [ray_peak]
    exact lt_of_lt_of_le (by norm_num : (-1:ℝ) < |-1|) (le_max_left _ _)
  exact ray_conflict C m.shAp q.w_axis (a:=1) (z:=-3) (b:=-1) (t:=-3)
    (q.w_zero _ _ _ _) (q.w_zero _ _ _ _) (minus _ (.inl rfl)) (minus _ (.inr rfl))
    zero_lt_one (ray_below C p (.inl rfl)).1 loss

lemma la_z : m.L C.Z=0 := by
  by_contra hz
  have plus (a : ℝ) (f : peak5 (ray C a 1) - peak5 (-ray C a 1) ≠ m.L C.Z) :
      OnSide m.u.w (ray C a 1) (fun y => peak5 y = m.S y) := by
    obtain ⟨u,v⟩ := q.pos_b 0 (-a) a zero_le_one
    have g : m.L (ray C a 1) = m.L C.Z := by
      have e : m.L (C.x 0 0 (-a) a 1) = 2*0 + 0*m.L C.D + 1*m.L C.Z := C.L_x _ _ _ _ _
      simpa only [ray,mul_zero,zero_mul,add_zero,zero_add,one_mul] using e
    exact q.h.pos_side (q.w_zero _ _ _ _) (q.h.force_pos (q.w_zero _ _ _ _) u v
      (g.symm ▸ f))
  obtain ⟨a,b,g⟩ := ray_avoid C (m.L C.Z)
  have f := (ray_large C).2.trans_ne (Ne.symm hz)
  exact ray_conflict C m.shS q.w_axis (a:=2) (z:=1) (b:=a) (t:=1)
    (q.w_zero _ _ _ _) (q.w_zero _ _ _ _) (plus _ f) (plus _ g) (by norm_num)
    (ray_large C).1 (by rw [ray_peak];exact b.trans_le (le_max_right _ _))

lemma mass : m.u.s*m.u.b C.Z + m.v.s*m.v.b C.Z = 1 := by
  have h := q.ls_z
  rw [m.LS_apply,q.la_z,zero_add] at h
  exact h

lemma via_tau {x : X} {F G : X → ℝ} (ht : tau C x=0) (hf : Shallow F) (hg : Shallow G)
    (e : F x = G x) (h : OnSide m.u.w x (fun y => F y=G y)) :
    ∃ a b : ℝ, ∀ᶠ y in 𝓝 x, F y = G y + a*tau C y + b*|tau C y| := by
  have g : OnSide m.u.w x (fun y => F y - G y = 0) :=
    h.refine (Eventually.of_forall fun _ k => sub_eq_zero.mpr k)
  obtain ⟨a,b,k⟩ := g.fold (hf.sub hg) q.h.ne (q.w_tau ht) (sub_eq_zero.mpr e)
  refine ⟨a*(m.u.w C.D/4),b*|m.u.w C.D/4|,?_⟩
  filter_upwards [k] with y hy
  rw [q.w,abs_mul] at hy
  linarith only [hy]

lemma nearS (x : X) (ht : tau C x=0) (hi : ∀ i : Fin 5, i ≠ C.π 4 → x i < x (C.π 4)) :
    ∃ a b : ℝ, ∀ᶠ y in 𝓝 x, m.S y = y (C.π 4) + a*tau C y + b*|tau C y| := by
  have g := q.pos_on q.ha q.la_z x ht hi
  have h : OnSide m.u.w x (fun y => peak5 y=m.S y) := q.h.pos_side (q.w_tau ht) g
  have e := peak_single hi
  exact q.via_tau (G:=fun y => y (C.π 4)) ht m.shS (Shallow.lin (atC C 4))
    ((q.h.peak_pos (q.w_tau ht) g).symm.trans e.self_of_nhds)
    (h.refine (e.mono fun _ hy he => he.symm.trans hy))

end Directed

end MaxFive.Twin.Deg
end
end

/- EqualDegPatch -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.Deg


variable {o : OddData} (C : Chart o)

lemma edge_rel (a b : ℝ) : a+rel (b-a) = max a b := by
  rcases le_total a b with h|h
  · rw [max_eq_right h,rel_of_nonneg (sub_nonneg.mpr h)]
    ring
  · rw [max_eq_left h,rel_of_nonpos (sub_nonpos.mpr h),add_zero]

lemma patch_base {x : X} (l : x (C.π 4) < x (C.π 0))
    (n : x (C.π 1) < max (x (C.π 2)) (x (C.π 3)))
    (g : min (x (C.π 2)) (x (C.π 3)) < x (C.π 0)) :
    peak5 x = base C x := by
  have p := peak5_ge x (C.π 0)
  have r := peak5_ge x (C.π 2)
  have s := peak5_ge x (C.π 3)
  have h : peak5 x = max (x (C.π 0)) (max (x (C.π 2)) (x (C.π 3))) := by
    apply le_antisymm _ (max_le p (max_le r s))
    obtain ⟨i,e⟩ := peak5_at x
    obtain ⟨j,rfl⟩ := C.π.surjective i
    rw [e]
    have m : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by fin_cases j <;> simp
    rcases m with rfl|rfl|rfl|rfl|rfl
    · exact le_max_left _ _
    · exact n.le.trans (le_max_right _ _)
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
    · exact l.le.trans (le_max_left _ _)
  rw [h,base]
  rcases le_total (x (C.π 2)) (x (C.π 3)) with t|t
  · rw [min_eq_left t] at g
    rw [max_eq_right t,rel_of_nonpos (sub_nonpos.mpr g.le),add_zero,edge_rel]
  · rw [min_eq_right t] at g
    rw [max_eq_left t,rel_of_nonpos (sub_nonpos.mpr g.le),add_zero,edge_rel]

lemma patch_near (ha : C.α=1) (c s t z : ℝ) (nz : z<0) (g : 0<s+|t|) :
    ∀ᶠ x in 𝓝 (C.x c 0 s t z), peak5 x = base C x := by
  let p := C.x c 0 s t z
  have a : p (C.π 4) < p (C.π 0) := by
    unfold p
    rw [C.x4,C.x0,ha,C.beta_zero ha]
    linarith only [nz]
  have b : p (C.π 1) < max (p (C.π 2)) (p (C.π 3)) := by
    unfold p
    rw [C.x1,C.x2,C.x3]
    rcases le_total 0 t with h|h
    · rw [abs_of_nonneg h] at g
      exact lt_of_lt_of_le (by linarith only [g]) (le_max_left _ _)
    · rw [abs_of_nonpos h] at g
      exact lt_of_lt_of_le (by linarith only [g]) (le_max_right _ _)
  have d : min (p (C.π 2)) (p (C.π 3)) < p (C.π 0) := by
    unfold p
    rw [C.x0,C.x2,C.x3]
    rcases le_total 0 t with h|h
    · rw [abs_of_nonneg h] at g
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith only [g])
    · rw [abs_of_nonpos h] at g
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith only [g])
  have h (i : Fin 5) : ContinuousAt (fun x : X => x (C.π i)) p :=
    (continuous_apply _).continuousAt
  filter_upwards [(h 4).eventually_lt (h 0) a,(h 1).eventually_lt ((h 2).max (h 3)) b,
    ((h 2).min (h 3)).eventually_lt (h 0) d] with x u v w
  exact patch_base C u v w

lemma patch_gap (ha : C.α=1) (c s t z : ℝ) (nz : z<0) (g : 0<s+|t|) :
    peak5 (C.x c 0 s t z) - peak5 (-C.x c 0 s t z) ≠ 2*c+z := by
  have f : z+s ≤ max |s| |t| :=
    (show z+s ≤ |s| by linarith only [nz,le_abs_self s]).trans (le_max_left _ _)
  rw [C.peak_x,C.peak_neg_x,ha,C.beta_zero ha]
  simp only [neg_zero,zero_add,one_mul,zero_mul,add_zero,sub_zero,max_eq_left f]
  apply ne_of_gt
  have b : max |s| |t| - z > max (max |s| |t|) (-z-s) :=
    max_lt (by linarith only [nz]) (by linarith only [g,le_max_right |s| |t|])
  linarith only [b]

def Residual (w : Form X) (F : X → ℝ) : Prop :=
  ∀ c s t : ℝ, 0<s+|t| →
    w (C.x c 0 s t (-1))=0 ∧ F (C.x c 0 s t (-1))=0 ∧
      OnSide w (C.x c 0 s t (-1)) (fun x => F x=0)

variable {w : Form X} {F : X → ℝ}

lemma glide (hf : Shallow F) (ne : w C.D ≠ 0) (h : Residual C w F)
    (c s t : ℝ) (st : |s| ≤ |t|) (v0 : w (C.x c 0 s t 0)=0) (x : X) :
    F (x+C.x c 0 s t 0) = F x := by
  let v := C.x c 0 s t 0
  let y := C.x 0 0 1 0 (-1)
  have g (r : ℝ) : w (y+r • v) = 0 ∧ F (y+r • v) = 0 ∧
      OnSide w (y+r • v) (fun x => F x = 0) := by
    have p : |r*s| ≤ |r*t| := by
      rw [abs_mul,abs_mul]
      exact mul_le_mul_of_nonneg_left st (abs_nonneg _)
    unfold y v
    rw [← C.x_smul,← C.x_add]
    simp only [mul_zero,zero_add,add_zero]
    exact h _ _ _ (by linarith only [p,neg_le_abs (r*s)])
  have shift := hf.affine_along_of_local v (by
    intro l hl
    let r := -l y/l v
    let d := C.D - (l C.D/l v) • v
    have dl : l d = 0 := by
      rw [show d=C.D-(l C.D/l v) • v from rfl,map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hl,sub_self]
    have dw : w d ≠ 0 := by
      have a : w v=0 := v0
      simp only [d,map_sub,map_smul,a,smul_zero,sub_zero]
      exact ne
    have f : l (y+r • v) = 0 := by
      rw [map_add,map_smul,smul_eq_mul,show r= -l y/l v from rfl,div_mul_cancel₀ _ hl,add_neg_cancel]
    obtain ⟨z,e,_,k⟩ := (g r).2.2.move (g r).1 d dl dw (Eventually.of_forall (fun _ => True.intro))
    exact ⟨z,e.trans f,0,k⟩)
  have a : F y = 0 := by simpa only [zero_smul,add_zero] using (g 0).2.1
  have b := (g 1).2.1
  rw [shift,a,zero_add,one_mul] at b
  simpa only [one_smul,b,mul_zero,add_zero] using shift x 1

theorem constant_fibers (ha : C.α=1) (hf : Shallow F) (ne : w C.D ≠ 0)
    (h : Residual C w F) (vh : ∀ c s t, w (C.x c 0 s t 0)=0)
    (x y : X) (p : tau C x=tau C y) (b : offset C x=offset C y) : F x = F y := by
  obtain ⟨c,d,s,t,z,e⟩ := C.x_surjective (x-y)
  have a := congrArg (tau C) e
  have f := congrArg (offset C) e
  rw [map_sub,p,sub_self,tau_x] at a
  rw [map_sub,b,sub_self,offset_x C ha] at f
  have d0 : d=0 := by linarith only [a]
  have z0 : z=0 := by linarith only [a,f]
  have r : y+C.x c 0 s s 0+C.x 0 0 0 (t-s) 0=x := by
    rw [add_assoc,← C.x_add]
    simp only [add_zero,show s+(t-s)=t by ring]
    rw [d0,z0] at e
    rw [e]
    abel
  rw [← r,glide C hf ne h 0 0 (t-s) (by rw [abs_zero];exact abs_nonneg _) (vh _ _ _),
    glide C hf ne h c s s le_rfl (vh _ _ _)]

end MaxFive.Twin.Deg
end
end

/- EqualDegBlock -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.Deg

variable {m : Twin} {k l : ℝ} {C : Chart m.oddData}

namespace Directed
variable (q : Directed m k l C)
include q

lemma patch (c s t z : ℝ) (nz : z<0) (g : 0<s+|t|) :
    m.Ap (C.x c 0 s t z) = base C (C.x c 0 s t z) ∧
    OnSide m.u.w (C.x c 0 s t z) (fun x => m.Ap x = base C x) := by
  have h := q.neg_active c s t z nz.le (patch_gap C q.ha c s t z nz g)
  have e := patch_near C q.ha c s t z nz g
  have p : OnSide m.u.w (C.x c 0 s t z) (fun y => peak5 y=m.Ap y) :=
    q.h.neg_side (q.w_zero _ _ _ _) h
  exact ⟨(q.h.peak_neg (q.w_zero _ _ _ _) h).symm.trans e.self_of_nhds,
    p.refine (e.mono fun _ a b => b.symm.trans a)⟩

lemma same (x y : X) (ht : tau C x=tau C y) (ho : offset C x=offset C y) :
    m.Ap x - base C x = m.Ap y - base C y := by
  have h : Residual C m.u.w (fun x => m.Ap x - base C x) := by
    intro c s t g
    obtain ⟨p,e⟩ := q.patch c s t (-1) (by norm_num) g
    exact ⟨q.w_zero _ _ _ _,sub_eq_zero.mpr p,
      e.refine (Eventually.of_forall fun _ u => sub_eq_zero.mpr u)⟩
  exact constant_fibers C q.ha (m.shAp.sub (base_sh C)) q.ne h (fun a b d => q.w_zero a b d 0)
    x y ht ho

lemma zero_on_z (a : ℝ) : m.Ap (a • C.Z) = 0 := by
  have n : m.u.g (-C.Z)=0 ∧ m.v.g (-C.Z)=0 := by
    rw [ref_z]
    exact q.h.neg_e_zero (j := C.π 4) (by rw [← ref_z C];exact q.hz)
  have e : m.Ap (-C.Z) = 0 := by
    rw [← q.h.peak_nonpos (x:=-C.Z) (by rw [map_neg,q.hz,neg_zero]) n.1.le n.2.le,
      Chart.Z,C.peak_neg_x]
    norm_num
  have p : m.Ap C.Z = 0 := by
    have g := q.h.oddA C.Z
    rwa [e,sub_zero,q.la_z] at g
  rcases le_total 0 a with a'|a'
  · rw [m.shAp.hom a',p,mul_zero]
  · rw [show a • C.Z = -a • -C.Z by simp,m.shAp.hom (neg_nonneg.mpr a'),e,mul_zero]

lemma flat (x : X) (ht : tau C x=0) : m.Ap x=base C x := by
  have p : tau C x = tau C (offset C x • C.Z) := by
    rw [ht,map_smul,Chart.Z,tau_x,mul_zero,smul_zero]
  have o : offset C x = offset C (offset C x • C.Z) := by
    rw [map_smul,smul_eq_mul,Chart.Z,offset_x C q.ha,sub_zero,mul_one]
  have e := q.same x _ p o
  have a : base C (offset C x • C.Z) = 0 := by
    simp [base,Chart.Z,Chart.x,Chart.raw,rel]
  rw [q.zero_on_z,a,sub_zero] at e
  exact sub_eq_zero.mp e

lemma nearA (x : X) (ht : tau C x=0) (ho : offset C x<0) :
    ∃ a b : ℝ, ∀ᶠ y in 𝓝 x, m.Ap y = base C y + a*tau C y + b*|tau C y| := by
  let z := C.x 0 0 1 0 (offset C x)
  obtain ⟨p,g⟩ := q.patch 0 1 0 (offset C x) ho (by norm_num)
  have t : tau C z=0 := by rw [show z=C.x 0 0 1 0 (offset C x) from rfl,tau_x,mul_zero]
  have o : offset C z=offset C x := by
    rw [show z=C.x 0 0 1 0 (offset C x) from rfl,offset_x C q.ha,sub_zero]
  obtain ⟨a,b,e⟩ := q.via_tau t m.shAp (base_sh C) p g
  have h : Tendsto (fun y : X => y-x+z) (𝓝 x) (𝓝 z) := by
    simpa using ((tendsto_id (x:=𝓝 x)).sub (tendsto_const_nhds (x:=x))).add
      (tendsto_const_nhds (x:=z))
  refine ⟨a,b,?_⟩
  filter_upwards [h.eventually e] with y hy
  have ty : tau C y = tau C (y-x+z) := by rw [map_add,map_sub,t,ht,sub_zero,add_zero]
  have oy : offset C y = offset C (y-x+z) := by rw [map_add,map_sub,o,sub_add_cancel]
  change m.Ap (y-x+z) = base C (y-x+z) + a*tau C (y-x+z) + b*|tau C (y-x+z)| at hy
  rw [← ty] at hy
  linarith only [q.same y (y-x+z) ty oy,hy]

theorem block : Block m k l C :=
  ⟨q.h,q.ha,q.hz,q.bu,q.bv,q.w,q.ne,q.mass,q.ub q.ha,q.vb q.ha,q.ls q.ha,
    q.same,q.flat,q.nearS,q.nearA⟩

end Directed

end MaxFive.Twin.Deg
end
end

/- EqualDegMixPair -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.Deg.Mix

abbrev Labels := Equiv.Perm (Fin 5)

def duo (a b : Fin 5) (x : X) := max (x a) (x b)

def Paired (A N : X → ℝ) (i : Fin 5) : Prop :=
  ∃ ρ : Labels, ρ 4 = i ∧ Jet A (-e5 i) (duo (ρ 0) (ρ 1)) ∧
    Jet N (-e5 i) (fun y => duo (ρ 0) (ρ 1) y - duo (ρ 2) (ρ 3) y)

private lemma extend (i : Fin 5) (π : Equiv.Perm (Fin 4)) :
    ∃ ρ : Labels, ρ 4 = i ∧ ∀ j : Fin 4, ρ j.castSucc = i.succAbove (π j) := by
  let f : Fin 5 → Fin 5 :=
    ![i.succAbove (π 0),i.succAbove (π 1),i.succAbove (π 2),i.succAbove (π 3),i]
  have g (j : Fin 4) : f j.castSucc = i.succAbove (π j) := by fin_cases j <;> rfl
  have hs : Function.Surjective f := by
    intro k
    rcases i.eq_self_or_eq_succAbove k with rfl|⟨j,rfl⟩
    · exact ⟨4,rfl⟩
    obtain ⟨l,rfl⟩ := π.surjective j
    exact ⟨l.castSucc,g l⟩
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr
    ⟨hs,rfl⟩),rfl,g⟩

private lemma full (i : Fin 5) (y : Fin 4 → ℝ) :
    ∃ (x : X) (t : ℝ), ∀ j, drop5 i x j = y j + t :=
  ⟨insert5 i y,0,by simp [drop5_insert5]⟩

lemma paired_of_local {A N : X → ℝ} (ha : Shallow A) (hn : Shallow N) (i : Fin 5)
    (h : ∀ᶠ y in 𝓝 (-e5 i), peak5 y = A y + rel (-N y)) : Paired A N i := by
  obtain ⟨R,hr,sr⟩ := ha.jet (-e5 i)
  obtain ⟨G,hg,sg⟩ := hn.jet (-e5 i)
  have hj : Jet (fun y => A y + rel (-N y)) (-e5 i)
      (fun y => fullPeak (drop5 i y)) := (Jet.peak5_neg_e i).congr h
  have z : -N (-e5 i) = 0 := by
    by_contra ne
    have sh := sr.add (sg.neg.relJet_of_ne ne)
    have eq := hj.unique (hr.add hg.neg.rectify)
    exact peak4_not_min_slice (drop5 i) (full i) sh sh
      (fun y => (congrFun eq y).trans (min_self _).symm)
  have eq := hj.unique (hr.add (hg.neg.rel_of_zero z))
  have hp (y : X) : MaxSaturation.peak (drop5 i y) = max (R y) (R y - G y) := by
    change fullPeak (drop5 i y) = _
    rw [congrFun eq y,rel,← max_add_add_left,add_zero,sub_eq_add_neg]
  obtain ⟨π,hu,hv⟩ := peak4_max_pairs_slice (drop5 i) (full i) sr (sr.sub sg) hp
  obtain ⟨ρ,hi,he⟩ := extend i π
  have a : R = duo (ρ 0) (ρ 1) := by
    rw [show ρ 0 = i.succAbove (π 0) from he 0,show ρ 1 = i.succAbove (π 1) from he 1]
    exact funext hu
  have b : ∀ y, R y - G y = duo (ρ 2) (ρ 3) y := by
    rw [show ρ 2 = i.succAbove (π 2) from he 2,show ρ 3 = i.succAbove (π 3) from he 3]
    exact hv
  refine ⟨ρ,hi,a ▸ hr,?_⟩
  have j : G = fun y => duo (ρ 0) (ρ 1) y - duo (ρ 2) (ρ 3) y := by
    funext y
    rw [← a,← b,sub_sub_cancel]
  rw [← j]
  exact hg

end MaxFive.Twin.Deg.Mix
end
end

