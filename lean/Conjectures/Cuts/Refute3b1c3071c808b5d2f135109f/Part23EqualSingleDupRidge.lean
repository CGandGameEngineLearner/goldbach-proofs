import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part02HorizontalLocal
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part03Jet
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part17CaseFrameModel
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part18EqualMixedStep
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part19EqualGermLine
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part22EqualDegPosSide

/- EqualSingleDupRidge -/
section
noncomputable section
open Filter Finset
open scoped Topology
namespace MaxFive.Twin.EqDC
variable {f : X → ℝ} {n L : Form X} {a b z : X}

def Side (n : Form X) (f : X → ℝ) (x : X) :=
  ∀ᶠ y in 𝓝 x, n y < 0 → f y = 0

def Lines (n : Form X) (f : X → ℝ) (a b z : X) :=
  ∀ t r : ℝ, r = 1 ∨ r = -1 →
    n (z + t • (a + r • b)) = 0 ∧ Side n f (z + t • (a + r • b))

def Smooth (L : Form X) (f : X → ℝ) :=
  ∃ x : X, L x = 0 ∧ ∃ p : Form X, ∀ᶠ y in 𝓝 x, f y = p y

theorem ray (x d : X) :
    Tendsto (fun t : ℝ => x + t • d) (𝓝[>] 0) (𝓝 x) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  simpa using (tendsto_const_nhds (x := x)).add (ht.smul (tendsto_const_nhds (x := d)))

theorem on_side {x d : X} (hx : n x = 0) (hd : n d ≠ 0)
    {P : X → Prop} (hp : ∀ᶠ y in 𝓝 x, n y < 0 → P y) :
    ∃ t : ℝ, n (x + t • d) < 0 ∧ ∀ᶠ y in 𝓝 (x + t • d), P y := by
  let r := -n d
  have hr : r * n d < 0 := by rw [show r = -n d by rfl, neg_mul]; exact neg_neg_of_pos (mul_self_pos.mpr hd)
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,h⟩ := (ht.and ((ray x (r • d)).eventually hp.eventually_nhds)).exists
  rw [smul_smul] at h
  have hneg : n (x + (t*r) • d) < 0 := by
    rw [map_add,hx,zero_add,map_smul,smul_eq_mul,mul_assoc]
    exact mul_neg_of_pos_of_neg ht hr
  refine ⟨t*r,hneg,?_⟩
  filter_upwards [h, n.continuous_of_finiteDimensional.continuousAt.eventually
    (eventually_lt_nhds hneg)] with y hy hy'
  exact hy hy'

theorem smooth_side (hn : n ≠ 0) (hl : L ≠ 0) (hk : LinearMap.ker L ≠ LinearMap.ker n)
    {x : X} (hL : L x = 0) (hx : n x = 0) {p : Form X}
    (h : ∀ᶠ y in 𝓝 x, n y < 0 → f y = p y) : Smooth L f := by
  obtain ⟨d,hd,he⟩ := Shallow.exists_ker_witness hl hn hk
  obtain ⟨t,_,ht⟩ := on_side hx he h
  exact ⟨x + t • d,by simp [hL,hd],p,ht⟩

theorem smooth_flip (hn : n ≠ 0) (hl : L ≠ 0) (hk : LinearMap.ker L ≠ LinearMap.ker n)
    {x : X} (hL : L x = 0) (hx : n x = 0) {p : Form X}
    (h : ∀ᶠ y in 𝓝 x, 0 < n y → f y = p y) : Smooth L f := by
  have he : LinearMap.ker (-n) = LinearMap.ker n := by ext y; simp
  exact smooth_side (neg_ne_zero.mpr hn) hl (by rw [he]; exact hk) hL
    (by rw [LinearMap.neg_apply,hx,neg_zero]) (p := p) (by simpa only [LinearMap.neg_apply,neg_neg_iff_pos] using h)

theorem Lines.swap (h : Lines n f a b z) : Lines n f b a z := by
  intro t r hr
  rcases hr with rfl|rfl
  · simpa only [one_smul,add_comm a b] using h t 1 (Or.inl rfl)
  · have he : (-t) • (a + (-1 : ℝ) • b) = t • (b + (-1 : ℝ) • a) := by
      rw [neg_smul,← smul_neg,neg_one_smul,neg_one_smul,neg_add,neg_neg,add_comm]
    rw [← he]
    exact h (-t) (-1) (Or.inr rfl)

theorem smooth_lines (hn : n ≠ 0) (ha : n a = 0) (h : Lines n f a b z)
    (he : L a ≠ 0) : Smooth L f := by
  have hl : L ≠ 0 := by intro e; exact he (by rw [e]; rfl)
  have hk : LinearMap.ker L ≠ LinearMap.ker n := by
    intro e
    exact he (show a ∈ LinearMap.ker L by rw [e]; exact ha)
  have hdir : ∃ r : ℝ, (r = 1 ∨ r = -1) ∧ L (a + r • b) ≠ 0 := by
    by_cases h1 : L (a + (1 : ℝ) • b) = 0
    · refine ⟨-1,Or.inr rfl,fun h2 => he ?_⟩
      simp only [map_add,map_smul,smul_eq_mul,one_mul,neg_one_mul] at h1 h2
      linarith only [h1,h2]
    exact ⟨1,Or.inl rfl,h1⟩
  obtain ⟨r,hr,hd⟩ := hdir
  obtain ⟨hx,hf⟩ := h (-L z / L (a + r • b)) r hr
  exact smooth_side hn hl hk (by rw [map_add,map_smul,smul_eq_mul,div_mul_cancel₀ _ hd,add_neg_cancel]) hx (p := 0) hf

theorem lines_zero (hf : Shallow f) (hn : n ≠ 0) (ha : n a = 0)
    (h : Lines n f a b z) (ho : f a = f (-a)) : f a = 0 := by
  obtain ⟨T,p,c,eq,_,_,_,sing⟩ := hf.intrinsic_ridges
  have zero (L : Form X) (hL : L ∈ T) : L a = 0 := by
    by_contra he
    obtain ⟨x,hx,q,hq⟩ := smooth_lines hn ha h he
    exact sing L hL x hx q 0 (by simpa using hq)
  have h1 : f a = p a := by
    rw [eq, sum_eq_zero (fun L hL => by rw [zero L hL,abs_zero,mul_zero]), add_zero]
  have h2 : f (-a) = -p a := by
    rw [eq, map_neg, sum_eq_zero (fun L hL => by rw [map_neg,zero L hL,neg_zero,abs_zero,mul_zero]), add_zero]
  linarith only [h1,h2,ho]

theorem lines_hinge (hf : Shallow f) (hn : n ≠ 0) (ha : n a = 0)
    (h : Lines n f a b z)
    (h0 : ∀ L : Form X, L ≠ 0 → LinearMap.ker L ≠ LinearMap.ker n → L a = 0 → Smooth L f) :
    ∃ c : ℝ, ∀ x : X, f x = c * rel (n x) := by
  obtain ⟨p,v,hv⟩ := hf.ridges {n} (by
    intro L hl hk
    by_cases he : L a = 0
    · exact h0 L hl (hk n (mem_singleton_self _)) he
    · exact smooth_lines hn ha h he)
  let q := p - v n • n
  have eq (x : X) : f x = q x + (2 * v n) * rel (n x) := by
    rw [hv, sum_singleton, rel_abs]
    simp only [q,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
    ring
  have hex : ∃ d, n d ≠ 0 := by
    by_contra! he
    exact hn (LinearMap.ext he)
  obtain ⟨d,hd⟩ := hex
  obtain ⟨hz,hs⟩ := h 0 1 (Or.inl rfl)
  obtain ⟨t,ht,hf0⟩ := on_side hz hd hs
  have he : (fun y => q y) =ᶠ[𝓝 (z + (0 : ℝ) • (a + (1 : ℝ) • b) + t • d)] (fun _ => 0) := by
    filter_upwards [hf0,n.continuous_of_finiteDimensional.continuousAt.eventually
      (eventually_lt_nhds ht)] with x hx hnx
    rw [eq,rel_of_nonpos hnx.le,mul_zero,add_zero] at hx
    exact hx
  have hq := ((Jet.lin q).congr he).unique (Jet.const 0)
  exact ⟨2*v n, fun x => by rw [eq,show q x = 0 from congrFun hq x,zero_add]⟩

end MaxFive.Twin.EqDC
end
end

/- EqualSingleDupBase -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.EqDC

structure Data (m : Twin) (l γ : ℝ) (π : Equiv.Perm (Fin 5)) : Prop where
  eq : m.EqPair 0 l
  gamma : 0 < γ
  axis : ∀ x : X, x (π 4) - x (π 0) = γ * m.v.b x
  sign : m.u.s = 1
  lo : ∀ x : X, m.v.b x = 0 → m.L x = x (π 2) + x (π 3)
  hi : ∀ x : X, m.v.b x = 0 → m.LS x = x (π 4) + x (π 1)

variable (π : Equiv.Perm (Fin 5))

def vec (a b c d e : ℝ) : X := fun i => ![a,b,c,d,e] (π.symm i)
def U : X := vec π 1 (-1) 0 0 1
def V : X := vec π 0 0 1 (-1) 0
def Y : X := vec π 1 (-1) 1 (-1) 1
def ZA : X := vec π 0 0 1 1 0
def ZS : X := vec π 1 1 0 0 1
def P (x : X) : ℝ := max (x (π 4)) (x (π 1))
def Q (x : X) : ℝ := max (x (π 2)) (x (π 3))
def A0 (m : Twin) (x : X) := m.Ap x - Q π x
def S0 (m : Twin) (x : X) := m.S x - P π x

lemma cover (i : Fin 5) : i = π 0 ∨ i = π 1 ∨ i = π 2 ∨ i = π 3 ∨ i = π 4 := by
  obtain ⟨k,rfl⟩ := π.surjective i
  fin_cases k <;> simp

lemma peak (x : X) : peak5 x = max (max (P π x) (Q π x)) (x (π 0)) := by
  refine le_antisymm ?_ (max_le (max_le (max_le (peak5_ge x _) (peak5_ge x _))
    (max_le (peak5_ge x _) (peak5_ge x _))) (peak5_ge x _))
  obtain ⟨i,hi⟩ := peak5_at x
  rw [hi]
  simp only [P,Q]
  rcases cover π i with rfl|rfl|rfl|rfl|rfl
  · exact le_max_right _ _
  · exact ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  · exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  · exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  · exact ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)

lemma sh_pair (i j : Fin 5) : Shallow (fun x : X => max (x i) (x j)) := by
  let a : Form X := LinearMap.proj i
  let b : Form X := LinearMap.proj j
  convert (Shallow.lin a).add (Shallow.hinge (b - a)) using 1
  funext x
  change max (x i) (x j) = x i + rel (x j - x i)
  rcases le_total (x i) (x j) with h|h
  · rw [max_eq_right h,rel_of_nonneg (sub_nonneg.mpr h)]; ring
  rw [max_eq_left h,rel_of_nonpos (sub_nonpos.mpr h),add_zero]

lemma shA (m : Twin) : Shallow (A0 π m) := m.shAp.sub (sh_pair _ _)
lemma shS0 (m : Twin) : Shallow (S0 π m) := m.shS.sub (sh_pair _ _)

lemma peak_Q {x : X} (hp : P π x < Q π x) (h0 : x (π 0) < Q π x) :
    ∀ᶠ y in 𝓝 x, peak5 y = Q π y := by
  have hc : Continuous (P π) := (continuous_apply _).max (continuous_apply _)
  have hd : Continuous (Q π) := (continuous_apply _).max (continuous_apply _)
  filter_upwards [hc.continuousAt.eventually_lt hd.continuousAt hp,
    (continuous_apply _).continuousAt.eventually_lt hd.continuousAt h0] with y hy hy'
  rw [peak π, max_eq_right hy.le, max_eq_left hy'.le]

variable {π} {m : Twin} {l γ : ℝ}
namespace Data
variable (D : Data m l γ π) {x : X}
include D

lemma lp : 0 < l := by simpa using D.eq.pos
lemma w (x : X) : m.u.w x = -(l*m.v.b x) := by rw [D.eq.dec,zero_mul,zero_sub]
lemma wz (h : m.v.b x = 0) : m.u.w x = 0 := by rw [D.w,h,mul_zero,neg_zero]
lemma wp (h : m.v.b x < 0) : 0 < m.u.w x := by
  rw [D.w]; exact neg_pos.mpr (mul_neg_of_pos_of_neg D.lp h)
lemma wn (h : 0 < m.v.b x) : m.u.w x < 0 := by
  rw [D.w]; exact neg_neg_of_pos (mul_pos D.lp h)

lemma ne : m.v.b ≠ 0 := by
  intro e
  exact D.eq.ne (LinearMap.ext fun x => by simp [D.w,e])

lemma zero (h : x (π 4) = x (π 0)) : m.v.b x = 0 :=
  (mul_eq_zero.mp ((D.axis x).symm.trans (sub_eq_zero.mpr h))).resolve_left D.gamma.ne'

lemma tie (h : m.v.b x = 0) : x (π 4) = x (π 0) :=
  sub_eq_zero.mp ((D.axis x).trans (by rw [h,mul_zero]))

lemma peak_eq (h : m.v.b x = 0) : peak5 x = max (P π x) (Q π x) := by
  rw [peak π,max_eq_left]
  rw [← D.tie h]
  exact (le_max_left _ _).trans (le_max_left _ _)

lemma peak_P (hp : Q π x < P π x) :
    ∀ᶠ y in 𝓝 x, 0 < m.v.b y → peak5 y = P π y := by
  have hc : Continuous (P π) := (continuous_apply _).max (continuous_apply _)
  have hd : Continuous (Q π) := (continuous_apply _).max (continuous_apply _)
  filter_upwards [hd.continuousAt.eventually_lt hc.continuousAt hp] with y hy
  intro h
  have h4 : y (π 0) ≤ y (π 4) := sub_nonneg.mp
    ((mul_pos D.gamma h).le.trans_eq (D.axis y).symm)
  rw [peak π,max_eq_left hy.le,max_eq_left (show y (π 0) ≤ P π y from h4.trans (le_max_left _ _))]

lemma odd_eq (h : m.v.b x = 0) :
    peak5 x - peak5 (-x) = m.L x + rel (m.u.g x) - rel (m.u.g (-x)) := by
  have hw := D.wz h
  have hw' : m.u.w (-x) = 0 := by rw [map_neg,hw,neg_zero]
  have hv := sub_eq_zero.mp ((D.eq.b_on' hw).symm.trans h)
  rw [D.eq.peak_on hw,D.eq.peak_on hw',D.sign,one_mul,one_mul,hv,← D.eq.oddA]
  ring

lemma u_pos (h : m.v.b x = 0) (he : m.L x < peak5 x - peak5 (-x)) : 0 < m.u.g x := by
  by_contra! hn
  rw [D.odd_eq h,rel_of_nonpos hn] at he
  linarith only [he,rel_nonneg (m.u.g (-x))]

lemma u_neg (h : m.v.b x = 0) (he : m.LS x < peak5 x - peak5 (-x)) : m.u.g x < 0 := by
  by_contra! hn
  rw [D.odd_eq h,rel_of_nonneg hn,m.LS_apply,h,mul_zero,add_zero,D.sign,one_mul,
    D.eq.b_on (D.wz h)] at he
  linarith only [he,le_rel (m.u.g (-x))]

lemma zeroU : m.v.b (U π) = 0 := D.zero (by simp [U,vec])
lemma zeroV : m.v.b (V π) = 0 := D.zero (by simp [V,vec])
lemma zeroY : m.v.b (Y π) = 0 := D.zero (by simp [Y,vec])

end Data
end MaxFive.Twin.EqDC
end
end

/- EqualSingleDupLines -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.EqDC
variable {π : Equiv.Perm (Fin 5)} {m : Twin} {l γ : ℝ}

lemma pair_height (c t : ℝ) :
    max (c + t) (c + -t) = c + |t| ∧ max (-(c + t)) (-(c + -t)) = -c + |t| := by
  rw [max_add_add_left,neg_add,neg_add,neg_neg,max_add_add_left,max_comm (-t),← abs_eq_max_neg]
  exact ⟨rfl,rfl⟩

namespace Data
variable (D : Data m l γ π)
include D

/-- Two lines of equal absolute tangential coordinates detect all ridges
that vary along the first pair. The added unit selects the other pair. -/
lemma linesA : Lines m.v.b (A0 π m) (U π) (V π) (ZA π) := by
  intro t r hr
  have hr' : |t*r| = |t| := by rcases hr with rfl|rfl <;> simp
  let x := ZA π + t • (U π + r • V π)
  have h0 : x (π 0) = t := by simp [x,ZA,U,V,vec]
  have h1 : x (π 1) = -t := by simp [x,ZA,U,V,vec]
  have h2 : x (π 2) = 1 + t*r := by simp [x,ZA,U,V,vec]
  have h3 : x (π 3) = 1 + -(t*r) := by simp [x,ZA,U,V,vec]
  have h4 : x (π 4) = t := by simp [x,ZA,U,V,vec]
  have hx : m.v.b x = 0 := D.zero (h4.trans h0.symm)
  have hn : m.v.b (-x) = 0 := by rw [map_neg,hx,neg_zero]
  have hp : P π x = |t| := by rw [P,h4,h1,abs_eq_max_neg]
  have hq : Q π x = 1 + |t| := by rw [Q,h2,h3,(pair_height _ _).1,hr']
  have hp' : P π (-x) = |t| := by
    rw [P,Pi.neg_apply,Pi.neg_apply,h4,h1,neg_neg,max_comm,abs_eq_max_neg]
  have hq' : Q π (-x) = -1 + |t| := by
    rw [Q,Pi.neg_apply,Pi.neg_apply,h2,h3,(pair_height _ _).2,hr']
  have hw : P π x < Q π x := by rw [hp,hq]; linarith
  have hg : m.u.g x < 0 := D.u_neg hx (by
    rw [D.hi x hx,h4,h1,D.peak_eq hx,D.peak_eq hn,max_eq_right hw.le,hq,hp',hq',
      max_eq_left (show -1 + |t| ≤ |t| by linarith)]
    linarith)
  refine ⟨hx,?_⟩
  have hx0 : x (π 0) < Q π x := by rw [← D.tie hx]; exact (le_max_left _ _).trans_lt hw
  change ∀ᶠ y in 𝓝 x, m.v.b y < 0 → m.Ap y - Q π y = 0
  filter_upwards [D.eq.u_neg_side (D.wz hx) hg,peak_Q π hw hx0] with y hy hy'
  exact fun h => sub_eq_zero.mpr ((hy (D.wp h)).symm.trans hy')

lemma linesS : Lines (-m.v.b) (S0 π m) (V π) (U π) (ZS π) := by
  intro t r hr
  have hr' : |t*r| = |t| := by rcases hr with rfl|rfl <;> simp
  let x := ZS π + t • (V π + r • U π)
  have h0 : x (π 0) = 1 + t*r := by simp [x,ZS,U,V,vec]
  have h1 : x (π 1) = 1 + -(t*r) := by simp [x,ZS,U,V,vec]
  have h2 : x (π 2) = t := by simp [x,ZS,U,V,vec]
  have h3 : x (π 3) = -t := by simp [x,ZS,U,V,vec]
  have h4 : x (π 4) = 1 + t*r := by simp [x,ZS,U,V,vec]
  have hx : m.v.b x = 0 := D.zero (h4.trans h0.symm)
  have hn : m.v.b (-x) = 0 := by rw [map_neg,hx,neg_zero]
  have hp : P π x = 1 + |t| := by rw [P,h4,h1,(pair_height _ _).1,hr']
  have hq : Q π x = |t| := by rw [Q,h2,h3,abs_eq_max_neg]
  have hp' : P π (-x) = -1 + |t| := by
    rw [P,Pi.neg_apply,Pi.neg_apply,h4,h1,(pair_height _ _).2,hr']
  have hq' : Q π (-x) = |t| := by
    rw [Q,Pi.neg_apply,Pi.neg_apply,h2,h3,neg_neg,max_comm,abs_eq_max_neg]
  have hw : Q π x < P π x := by rw [hp,hq]; linarith
  have hg : 0 < m.u.g x := D.u_pos hx (by
    rw [D.lo x hx,h2,h3,D.peak_eq hx,D.peak_eq hn,max_eq_left hw.le,hp,hp',hq',
      max_eq_right (show -1 + |t| ≤ |t| by linarith)]
    linarith)
  refine ⟨show (-m.v.b) x = 0 by rw [LinearMap.neg_apply,hx,neg_zero],?_⟩
  change ∀ᶠ y in 𝓝 x, -m.v.b y < 0 → m.S y - P π y = 0
  filter_upwards [D.eq.u_pos_side (D.wz hx) hg,D.peak_P hw] with y hy hy'
  intro h
  have he := neg_neg_iff_pos.mp h
  exact sub_eq_zero.mpr ((hy (D.wn he)).symm.trans (hy' he))

lemma atU : m.Ap (U π) = 0 := by
  have ho : m.Ap (U π) = m.Ap (-U π) := sub_eq_zero.mp
    ((D.eq.oddA _).trans ((D.lo _ D.zeroU).trans (by simp [U,vec])))
  have hz := lines_zero (shA π m) D.ne D.zeroU D.linesA
    (by simp only [A0,ho]; simp [U,vec,Q])
  simpa [A0,Q,U,vec] using hz

lemma atV : m.S (V π) = 0 := by
  have ho : m.S (V π) = m.S (-V π) := sub_eq_zero.mp
    ((D.eq.oddS _).trans ((D.hi _ D.zeroV).trans (by simp [V,vec])))
  have hz := lines_zero (shS0 π m) (neg_ne_zero.mpr D.ne)
    (show (-m.v.b) (V π) = 0 by rw [LinearMap.neg_apply,D.zeroV,neg_zero]) D.linesS
    (by simp only [S0,ho]; simp [V,vec,P])
  simpa [S0,P,V,vec] using hz

/-- The remaining candidate ridges meet the opposite axis where the
maximum already agrees with one shallow base on an open side. -/
lemma formA : ∃ a : ℝ, ∀ x, m.Ap x = Q π x + a * rel (m.v.b x) := by
  have hw := D.wz D.zeroV
  have hp : peak5 (V π) = 1 := by norm_num [peak π,Q,P,V,vec]
  have hn : m.u.g (V π) < 0 ∨ m.v.g (V π) < 0 := by
    by_contra! h
    have he := D.eq.peak_nonneg hw h.1 h.2
    rw [hp,D.atV] at he
    exact one_ne_zero he
  have hq := peak_Q π (x := V π) (by norm_num [P,Q,V,vec]) (by norm_num [Q,V,vec])
  have hs (L : Form X) (hl : L ≠ 0) (hk : LinearMap.ker L ≠ LinearMap.ker m.v.b)
      (hz : L (V π) = 0) : Smooth L (A0 π m) := by
    rcases D.eq.neg_side hw hn with h|h
    · refine smooth_side D.ne hl hk hz D.zeroV (p := 0) ?_
      filter_upwards [h,hq] with y hy hy'
      exact fun he => sub_eq_zero.mpr ((hy (D.wp he)).symm.trans hy')
    · refine smooth_flip D.ne hl hk hz D.zeroV (p := 0) ?_
      filter_upwards [h,hq] with y hy hy'
      exact fun he => sub_eq_zero.mpr ((hy (D.wn he)).symm.trans hy')
  obtain ⟨a,ha⟩ := lines_hinge (shA π m) D.ne D.zeroV D.linesA.swap hs
  refine ⟨a,fun x => ?_⟩
  have h := ha x
  unfold A0 at h
  linarith only [h]

lemma formS : ∃ c : ℝ, ∀ x, m.S x = P π x + c * rel (-m.v.b x) := by
  have hw := D.wz D.zeroU
  have hp : peak5 (U π) = 1 := by norm_num [peak π,Q,P,U,vec]
  have hn : 0 < m.u.g (U π) ∨ 0 < m.v.g (U π) := by
    by_contra! h
    have he := D.eq.peak_nonpos hw h.1 h.2
    rw [hp,D.atU] at he
    exact one_ne_zero he
  have hQ : Q π (U π) < U π (π 4) := by norm_num [Q,U,vec]
  have h1 : U π (π 1) < U π (π 4) := by norm_num [U,vec]
  have hz : (-m.v.b) (U π) = 0 := by rw [LinearMap.neg_apply,D.zeroU,neg_zero]
  have hc : Continuous (Q π) := (continuous_apply _).max (continuous_apply _)
  have hd : Continuous (fun x : X => x (π 4)) := continuous_apply _
  have hs (L : Form X) (hl : L ≠ 0) (hk : LinearMap.ker L ≠ LinearMap.ker (-m.v.b))
      (hL : L (U π) = 0) : Smooth L (S0 π m) := by
    rcases D.eq.pos_side hw hn with h|h
    · let p : Form X := (LinearMap.proj (π 0) : Form X) - (LinearMap.proj (π 4) : Form X)
      refine smooth_flip (neg_ne_zero.mpr D.ne) hl hk hL hz (p := p) ?_
      filter_upwards [h,hc.continuousAt.eventually_lt hd.continuousAt hQ,
        (continuous_apply _).continuousAt.eventually_lt hd.continuousAt h1] with y hy hyq hy1
      intro he
      have hneg : m.v.b y < 0 := neg_pos.mp he
      have h4 : y (π 4) < y (π 0) := sub_neg.mp
        ((D.axis y).trans_lt (mul_neg_of_pos_of_neg D.gamma hneg))
      change m.S y - P π y = y (π 0) - y (π 4)
      rw [← hy (D.wp hneg),peak π,P,max_eq_left hy1.le,max_eq_left hyq.le,max_eq_right h4.le]
    · refine smooth_side (neg_ne_zero.mpr D.ne) hl hk hL hz (p := 0) ?_
      filter_upwards [h,D.peak_P (hQ.trans_le (le_max_left _ _))] with y hy hy'
      intro he
      have hpos : 0 < m.v.b y := neg_neg_iff_pos.mp he
      exact sub_eq_zero.mpr ((hy (D.wn hpos)).symm.trans (hy' hpos))
  obtain ⟨c,hc⟩ := lines_hinge (shS0 π m) (neg_ne_zero.mpr D.ne) hz D.linesS.swap hs
  refine ⟨c,fun x => ?_⟩
  have h := hc x
  rw [S0,LinearMap.neg_apply] at h
  linarith only [h]

end Data
end MaxFive.Twin.EqDC
end
end

/- EqualSingleDupZero -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.EqDC.Data
variable {π : Equiv.Perm (Fin 5)} {m : Twin} {l γ : ℝ} (D : Data m l γ π)
include D

lemma hit_pos {x : X} (h : x (π 0) < x (π 4)) : 0 < m.v.b x :=
  pos_of_mul_pos_right ((sub_pos.mpr h).trans_eq (D.axis x)) D.gamma.le

lemma hit_neg {x : X} (h : x (π 4) < x (π 0)) : m.v.b x < 0 := by
  by_contra! hn
  exact (sub_neg.mpr h).not_ge ((mul_nonneg D.gamma.le hn).trans_eq (D.axis x).symm)

lemma at_first {c : ℝ} (hA : ∀ x, m.Ap x = Q π x)
    (hS : ∀ x, m.S x = P π x + c * rel (-m.v.b x)) :
    m.u.g (-e5 (π 0)) = 0 ∧ m.v.g (-e5 (π 0)) = 0 := by
  let x := -e5 (π 0)
  have hx : 0 < m.v.b x := D.hit_pos (by norm_num [x,e5,Pi.single_apply])
  have ha : m.Ap x = 0 := by rw [hA]; simp [x,Q,e5,Pi.single_apply]
  have hs : m.S x = 0 := by
    rw [hS,rel_of_nonpos (neg_nonpos.mpr hx.le),mul_zero,add_zero]
    simp [x,P,e5,Pi.single_apply]
  rw [S,D.sign,ha,zero_add,one_mul] at hs
  have hi : m.u.g x = 0 ∨ m.v.g x = 0 := D.eq.some_zero _
  change m.u.g x = 0 ∧ m.v.g x = 0
  rcases m.v.sign with h|h <;> rw [h] at hs <;>
    rcases hi with hu|hu <;> constructor <;> linarith only [hs,hu]

lemma no_positive {c : ℝ} (hv : m.v.s = 1) (hA : ∀ x, m.Ap x = Q π x)
    (hS : ∀ x, m.S x = P π x + c * rel (-m.v.b x)) : False := by
  let x := -e5 (π 0)
  have hx : 0 < m.v.b x := D.hit_pos (by norm_num [x,e5,Pi.single_apply])
  have ha : m.Ap x = 0 := by rw [hA]; simp [x,Q,e5,Pi.single_apply]
  have hu : m.u.g x = 0 := (D.at_first hA hS).1
  have hw := D.wn hx
  rw [PairGate.w_apply,D.sign,one_mul] at hw
  have hg : 0 < m.u.minus.g x := by
    change 0 < m.u.g x - m.u.delta x
    rw [hu,zero_sub]
    exact neg_pos.mpr hw
  have hm : peak5 x = 0 := peak5_neg_e _
  have he := m.minus x
  rw [hm,← D.eq.equalA,ha,Gate.val,Gate.val] at he
  change (0 : ℝ) = 0 + m.u.s * rel (m.u.minus.g x) + m.v.s * rel (m.v.minus.g x) + m.q x at he
  rw [D.sign,hv,one_mul,one_mul,rel_of_nonneg hg.le] at he
  linarith only [he,hg,rel_nonneg (m.v.minus.g x),m.q_nonneg x]

lemma no_flat (hv : m.v.s = -1) (hA : ∀ x, m.Ap x = Q π x)
    (hS : ∀ x, m.S x = P π x + 0 * rel (-m.v.b x)) : False := by
  have he := D.eq.mixed_le D.sign hv (e5 (π 0))
  rw [peak5_e,hA,hS] at he
  norm_num [Q,P,e5,Pi.single_apply] at he

lemma nonneg {x : X} (hv : m.v.s = -1) (ha : m.Ap x = 0)
    (hs : m.S x = 1) (hm : peak5 x = 1) : 0 ≤ m.v.g x := by
  by_contra! hn
  rw [EqPair.mixed_S D.sign hv,ha,zero_add] at hs
  rw [EqPair.mixed_plus D.sign hv,ha,rel_of_nonpos hn.le] at hm
  rcases le_total (m.u.g x) 0 with h|h
  · rw [rel_of_nonpos h] at hm
    linarith only [hm,m.p_nonneg x]
  rw [rel_of_nonneg h] at hm
  linarith only [hm,hs,hn,m.p_nonneg x]

/-- At the two positive axes the second gate is nonnegative, whereas
the two negative axes have values zero and minus one. Their odd
differences cannot sum to zero on the equal-coordinate hyperplane. -/
lemma no_gamma (hv : m.v.s = -1) (hA : ∀ x, m.Ap x = Q π x)
    (hS : ∀ x, m.S x = P π x + γ * rel (-m.v.b x)) : False := by
  let x := e5 (π 0)
  let y := e5 (π 4)
  have hx : m.v.b x < 0 := D.hit_neg (by norm_num [x,e5,Pi.single_apply])
  have hy : 0 < m.v.b y := D.hit_pos (by norm_num [y,e5,Pi.single_apply])
  have h1 : m.S x = 1 := by
    rw [hS,rel_of_nonneg (neg_nonneg.mpr hx.le),mul_neg,← D.axis]
    norm_num [x,P,e5,Pi.single_apply]
  have h2 : m.S y = 1 := by
    rw [hS,rel_of_nonpos (neg_nonpos.mpr hy.le)]
    norm_num [y,P,e5,Pi.single_apply]
  have h3 : m.S (-y) = 1 := by
    have hn : m.v.b (-y) < 0 := by rw [map_neg]; exact neg_neg_of_pos hy
    rw [hS,rel_of_nonneg (neg_nonneg.mpr hn.le),mul_neg,← D.axis]
    norm_num [y,P,e5,Pi.single_apply]
  have h4 : m.Ap (-y) = 0 := by rw [hA]; simp [Q,y,e5,Pi.single_apply]
  have h5 : m.u.g (-y) = 0 := D.eq.mixed_zero D.sign hv (π 4)
    (show peak5 (-y) < m.S (-y) by rw [h3,show peak5 (-y) = 0 from peak5_neg_e _]; norm_num)
  rw [EqPair.mixed_S D.sign hv,h4,h5] at h3
  have h6 : m.v.g (-x) = 0 := (D.at_first hA hS).2
  have h7 : 0 ≤ m.v.g x := D.nonneg hv (by rw [hA]; simp [Q,x,e5,Pi.single_apply]) h1 (peak5_e _)
  have h8 : 0 ≤ m.v.g y := D.nonneg hv (by rw [hA]; simp [Q,y,e5,Pi.single_apply]) h2 (peak5_e _)
  have h9 : m.v.b (x+y) = 0 := D.zero (by simp [x,y,e5,Pi.single_apply])
  obtain ⟨p,hp⟩ := m.v.sh.odd
  rw [D.eq.b_on' (D.wz h9),hp,map_add,← hp x,← hp y] at h9
  linarith only [h3,h6,h7,h8,h9]

/-- Perturb either pair equally within the hyperplane. A strict gate
sign persists and forces the losing pair to give the maximum. -/
lemma tie_zero {x : X} (hx : m.v.b x = 0) (he : P π x = Q π x)
    (ha : ∀ y, m.v.b y = 0 → m.Ap y = Q π y)
    (hs : ∀ y, m.v.b y = 0 → m.S y = P π y) :
    m.u.g x = 0 ∧ m.v.g x = 0 := by
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hneg : ¬ (m.u.g x < 0 ∨ m.v.g x < 0) := by
    intro h
    have hc : ∀ᶠ y in 𝓝 x, m.u.g y < 0 ∨ m.v.g y < 0 := by
      rcases h with h|h
      · exact (m.u.sh.cont.continuousAt.eventually (eventually_lt_nhds h)).mono fun _ e => .inl e
      exact (m.v.sh.cont.continuousAt.eventually (eventually_lt_nhds h)).mono fun _ e => .inr e
    obtain ⟨t,ht,hg⟩ := (ht.and ((ray x (ZS π)).eventually hc)).exists
    let y := x + t • ZS π
    have hy : m.v.b y = 0 := by
      have hz : m.v.b (ZS π) = 0 := D.zero (by simp [ZS,vec])
      simp [y,hx,hz]
    have hp : P π y = P π x + t := by simp [P,y,ZS,vec,max_add_add_right]
    have hq : Q π y = Q π x := by simp [Q,y,ZS,vec]
    have hm : peak5 y = m.Ap y := D.eq.peak_neg (D.wz hy) hg
    rw [D.peak_eq hy,ha y hy,max_eq_right_iff] at hm
    rw [hp,hq,he] at hm
    linarith only [hm,ht]
  have hpos : ¬ (0 < m.u.g x ∨ 0 < m.v.g x) := by
    intro h
    have hc : ∀ᶠ y in 𝓝 x, 0 < m.u.g y ∨ 0 < m.v.g y := by
      rcases h with h|h
      · exact (m.u.sh.cont.continuousAt.eventually (eventually_gt_nhds h)).mono fun _ e => .inl e
      exact (m.v.sh.cont.continuousAt.eventually (eventually_gt_nhds h)).mono fun _ e => .inr e
    obtain ⟨t,ht,hg⟩ := (ht.and ((ray x (ZA π)).eventually hc)).exists
    let y := x + t • ZA π
    have hy : m.v.b y = 0 := by
      have hz : m.v.b (ZA π) = 0 := D.zero (by simp [ZA,vec])
      simp [y,hx,hz]
    have hp : P π y = P π x := by simp [P,y,ZA,vec]
    have hq : Q π y = Q π x + t := by simp [Q,y,ZA,vec,max_add_add_right]
    have hm : peak5 y = m.S y := D.eq.peak_pos (D.wz hy) hg
    rw [D.peak_eq hy,hs y hy,max_eq_left_iff] at hm
    rw [hp,hq,he] at hm
    linarith only [hm,ht]
  push Not at hneg hpos
  exact ⟨le_antisymm hpos.1 hneg.1,le_antisymm hpos.2 hneg.2⟩

end MaxFive.Twin.EqDC.Data
end
end

/- EqualSingleDupJet -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.EqDC
variable (π : Equiv.Perm (Fin 5))

abbrev Plane := Fin 3 → ℝ
abbrev Arrow := Plane →ₗ[ℝ] X

def dir (a b c d e : Form Plane) : Arrow where
  toFun u := vec π (a u) (b u) (c u) (d u) (e u)
  map_add' x y := by
    funext i
    rcases cover π i with rfl|rfl|rfl|rfl|rfl <;> simp [vec]
  map_smul' t x := by
    funext i
    rcases cover π i with rfl|rfl|rfl|rfl|rfl <;> simp [vec]

/-- Directions use coordinates r, z, h. The first two rows keep the original
orientation, the other two reverse both gates. In each pair the base point
is first the positive corner and then its negative. -/
def d₀ (γ : ℝ) : Arrow :=
  dir π ((LinearMap.proj 0 : Form Plane) - γ • (LinearMap.proj 2 : Form Plane)) (-(LinearMap.proj 1 : Form Plane)) 0 0 ((LinearMap.proj 0 : Form Plane))
def d₁ (γ : ℝ) : Arrow :=
  dir π (-(LinearMap.proj 1 : Form Plane) - γ • (LinearMap.proj 2 : Form Plane)) ((LinearMap.proj 0 : Form Plane)) 0 0 (-(LinearMap.proj 1 : Form Plane))
def d₂ (γ : ℝ) : Arrow :=
  dir π 0 0 ((LinearMap.proj 0 : Form Plane)) (-(LinearMap.proj 1 : Form Plane)) ((-γ) • (LinearMap.proj 2 : Form Plane))
def d₃ (γ : ℝ) : Arrow :=
  dir π 0 0 (-(LinearMap.proj 1 : Form Plane)) ((LinearMap.proj 0 : Form Plane)) ((-γ) • (LinearMap.proj 2 : Form Plane))

lemma peakY : peakJet (Y π) = fun d => max (max (d (π 0)) (d (π 2))) (d (π 4)) := by
  refine peakJet_three (by simp [Y,vec]) (by simp [Y,vec]) ?_
  intro i hi hj hk
  rcases cover π i with rfl|rfl|rfl|rfl|rfl <;> norm_num [Y,vec] at *

lemma peakN : peakJet (-Y π) = fun d => max (d (π 1)) (d (π 3)) := by
  refine peakJet_two (by simp [Y,vec]) ?_
  intro i hi hj
  rcases cover π i with rfl|rfl|rfl|rfl|rfl <;> norm_num [Y,vec] at *

/-- The corrections are signed coefficients of the positive and negative
parts of the transverse form. No a priori sign bound on them is needed. -/
structure Ready (m : Twin) (l γ a c : ℝ) (ρ : Equiv.Perm (Fin 5)) : Prop extends Data m l γ ρ where
  A : ∀ x, m.Ap x = Q ρ x + a * rel (m.v.b x)
  S : ∀ x, m.S x = P ρ x + c * rel (-m.v.b x)
  u : m.u.g (Y ρ) = 0
  v : m.v.g (Y ρ) = 0
  un : m.u.g (-Y ρ) = 0
  vn : m.v.g (-Y ρ) = 0

namespace Ready
variable {π} {m : Twin} {l γ a c B : ℝ} (R : Ready m l γ a c π)
include R

lemma zeroN : m.v.b (-Y π) = 0 := by rw [map_neg,R.toData.zeroY,neg_zero]
lemma zeroFY : m.flipBoth.v.b (Y π) = 0 := by rw [m.flipBoth_b',LinearMap.neg_apply,R.toData.zeroY,neg_zero]
lemma zeroFN : m.flipBoth.v.b (-Y π) = 0 := by rw [map_neg,R.zeroFY,neg_zero]

lemma jAY : Jet m.Ap (Y π) (fun d => d (π 2) + a * rel (m.v.b d)) := by
  rw [show m.Ap = _ from funext R.A]
  have hj : Jet (Q π) (Y π) (fun d => d (π 2)) :=
    (Jet.lin (LinearMap.proj (π 2) : Form X)).max_left (Jet.lin (LinearMap.proj (π 3) : Form X))
      (by change Y π (π 3) < Y π (π 2); norm_num [Y,vec])
  exact hj.add (((Jet.lin m.v.b).rel_of_zero R.toData.zeroY).mul a)

lemma jAN : Jet m.Ap (-Y π) (fun d => d (π 3) + a * rel (m.v.b d)) := by
  rw [show m.Ap = _ from funext R.A]
  have hj : Jet (Q π) (-Y π) (fun d => d (π 3)) :=
    (Jet.lin (LinearMap.proj (π 2) : Form X)).max_right (Jet.lin (LinearMap.proj (π 3) : Form X))
      (by change (-Y π) (π 2) < (-Y π) (π 3); norm_num [Y,vec])
  exact hj.add (((Jet.lin m.v.b).rel_of_zero R.zeroN).mul a)

lemma jSY : Jet m.S (Y π) (fun d => d (π 4) + c * rel (-m.v.b d)) := by
  rw [show m.S = _ from funext R.S]
  have hj : Jet (P π) (Y π) (fun d => d (π 4)) :=
    (Jet.lin (LinearMap.proj (π 4) : Form X)).max_left (Jet.lin (LinearMap.proj (π 1) : Form X))
      (by change Y π (π 1) < Y π (π 4); norm_num [Y,vec])
  exact hj.add (((Jet.lin m.v.b).neg.rel_of_zero (by rw [R.toData.zeroY,neg_zero])).mul c)

lemma jSN : Jet m.S (-Y π) (fun d => d (π 1) + c * rel (-m.v.b d)) := by
  rw [show m.S = _ from funext R.S]
  have hj : Jet (P π) (-Y π) (fun d => d (π 1)) :=
    (Jet.lin (LinearMap.proj (π 4) : Form X)).max_right (Jet.lin (LinearMap.proj (π 1) : Form X))
      (by change (-Y π) (π 4) < (-Y π) (π 1); norm_num [Y,vec])
  exact hj.add (((Jet.lin m.v.b).neg.rel_of_zero (by rw [R.zeroN,neg_zero])).mul c)

lemma dir0 (d : Plane) : m.v.b (d₀ π γ d) = d 2 := by
  apply mul_left_cancel₀ R.gamma.ne'
  rw [← R.axis]
  simp [d₀,dir,vec]
  <;> ring

lemma dir1 (d : Plane) : m.v.b (d₁ π γ d) = d 2 := by
  apply mul_left_cancel₀ R.gamma.ne'
  rw [← R.axis]
  simp [d₁,dir,vec]
  <;> ring

lemma dir2 (d : Plane) : m.v.b (d₂ π γ d) = -d 2 := by
  apply mul_left_cancel₀ R.gamma.ne'
  rw [← R.axis]
  simp [d₂,dir,vec]

lemma dir3 (d : Plane) : m.v.b (d₃ π γ d) = -d 2 := by
  apply mul_left_cancel₀ R.gamma.ne'
  rw [← R.axis]
  simp [d₃,dir,vec]

lemma pY {d : X} (h : m.v.b d = 1) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      m.S (Y π + t • d) = m.S (Y π) + t * d (π 4) ∧
      m.Ap (Y π + t • d) = m.Ap (Y π) + t * (d (π 2) + a) := by
  simpa only [h,rel_of_nonneg zero_le_one,rel_of_nonpos (neg_nonpos.mpr zero_le_one),
    mul_zero,add_zero,mul_one] using (R.jSY d).and (R.jAY d)

lemma pN {d : X} (h : m.v.b d = 1) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      m.S (-Y π + t • d) = m.S (-Y π) + t * d (π 1) ∧
      m.Ap (-Y π + t • d) = m.Ap (-Y π) + t * (d (π 3) + a) := by
  simpa only [h,rel_of_nonneg zero_le_one,rel_of_nonpos (neg_nonpos.mpr zero_le_one),
    mul_zero,add_zero,mul_one] using (R.jSN d).and (R.jAN d)

lemma nY {d : X} (h : m.v.b d = -1) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      m.S (Y π + t • d) = m.S (Y π) + t * (d (π 4) + c) ∧
      m.Ap (Y π + t • d) = m.Ap (Y π) + t * d (π 2) := by
  simpa only [h,neg_neg,rel_of_nonneg zero_le_one,rel_of_nonpos (neg_nonpos.mpr zero_le_one),
    mul_zero,add_zero,mul_one] using (R.jSY d).and (R.jAY d)

lemma nN {d : X} (h : m.v.b d = -1) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      m.S (-Y π + t • d) = m.S (-Y π) + t * (d (π 1) + c) ∧
      m.Ap (-Y π + t • d) = m.Ap (-Y π) + t * d (π 3) := by
  simpa only [h,neg_neg,rel_of_nonneg zero_le_one,rel_of_nonpos (neg_nonpos.mpr zero_le_one),
    mul_zero,add_zero,mul_one] using (R.jSN d).and (R.jAN d)

/-- On the positive transverse slice the two bases have slopes r and a.
On the opposite slice the free coordinate z only affects the upper base. -/
lemma uprightY (hn : 0 < m.N (Y π)) (hb : -m.v.s * B = a) :
    m.EqGerm (Y π) (d₀ π γ) B := by
  refine ⟨hn,R.u,R.v,R.toData.zeroY,R.un,R.dir0,?_,c,0,?_⟩
  · intro d hd
    constructor
    · have he : d 0 - γ ≤ d 0 := sub_le_self _ R.gamma.le
      rw [peakY]
      simpa [d₀,dir,vec,hd,rel] using
        (show max (max (d 0 - γ) 0) (d 0) = max 0 (d 0) by
          rw [max_right_comm,max_eq_right he,max_comm])
    · rw [hb]
      simpa [d₀,dir,vec] using R.pY ((R.dir0 d).trans hd)
  · intro d hd
    have hx : m.v.b (-(d₀ π γ d)) = -1 := by rw [map_neg,R.dir0,hd]
    simpa [d₀,dir,vec] using R.nN hx

lemma uprightN (hn : 0 < m.N (-Y π)) (hb : -m.v.s * B = a) :
    m.EqGerm (-Y π) (d₁ π γ) B := by
  refine ⟨hn,R.un,R.vn,R.zeroN,by rw [neg_neg]; exact R.u,R.dir1,?_,c,0,?_⟩
  · intro d hd
    constructor
    · rw [peakN]
      simp [d₁,dir,vec,rel,max_comm]
    · rw [hb]
      simpa [d₁,dir,vec] using R.pN ((R.dir1 d).trans hd)
  · intro d hd
    have hx : m.v.b (-(d₁ π γ d)) = -1 := by rw [map_neg,R.dir1,hd]
    simpa [d₁,dir,vec] using R.nY hx

lemma turnedY (hn : 0 < m.N (Y π)) (hb : -m.v.s * B = -γ + c) :
    m.flipBoth.EqGerm (Y π) (d₂ π γ) B := by
  refine ⟨hn,neg_eq_zero.mpr R.u,neg_eq_zero.mpr R.v,R.zeroFY,neg_eq_zero.mpr R.un,
    fun d => ?_,?_,a,0,?_⟩
  · rw [m.flipBoth_b',LinearMap.neg_apply,R.dir2,neg_neg]
  · intro d hd
    constructor
    · rw [peakY]
      have he : -γ ≤ max 0 (d 0) := (neg_nonpos.mpr R.gamma.le).trans (le_max_left _ _)
      simpa [d₂,dir,vec,hd,rel] using max_eq_left he
    · have hb' : -m.flipBoth.v.s * B = -γ + c := hb
      simp only [m.flipBoth_S,m.flipBoth_Ap,hb']
      have hx : m.v.b (d₂ π γ d) = -1 := by rw [R.dir2,hd]
      simpa [d₂,dir,vec,hd] using (R.nY hx).mono fun _ h => h.symm
  · intro d hd
    simp only [m.flipBoth_S,m.flipBoth_Ap]
    have hx : m.v.b (-(d₂ π γ d)) = 1 := by rw [map_neg,R.dir2,hd,neg_neg]
    simpa [d₂,dir,vec] using (R.pN hx).mono fun _ h => h.symm

lemma turnedN (hn : 0 < m.N (-Y π)) (hb : -m.v.s * B = c) :
    m.flipBoth.EqGerm (-Y π) (d₃ π γ) B := by
  refine ⟨hn,neg_eq_zero.mpr R.un,neg_eq_zero.mpr R.vn,R.zeroFN,
    by rw [neg_neg]; exact neg_eq_zero.mpr R.u,fun d => ?_,?_,a,γ,?_⟩
  · rw [m.flipBoth_b',LinearMap.neg_apply,R.dir3,neg_neg]
  · intro d hd
    constructor
    · rw [peakN]
      simp [d₃,dir,vec,rel]
    · have hb' : -m.flipBoth.v.s * B = c := hb
      simp only [m.flipBoth_S,m.flipBoth_Ap,hb']
      have hx : m.v.b (d₃ π γ d) = -1 := by rw [R.dir3,hd]
      simpa [d₃,dir,vec] using (R.nN hx).mono fun _ h => h.symm
  · intro d hd
    simp only [m.flipBoth_S,m.flipBoth_Ap,neg_neg]
    have hx : m.v.b (-(d₃ π γ d)) = 1 := by rw [map_neg,R.dir3,hd,neg_neg]
    simpa [d₃,dir,vec,hd] using (R.pY hx).mono fun _ h => h.symm

end Ready
end MaxFive.Twin.EqDC
end
end

/- EqualSingleDup -/
section
noncomputable section
namespace MaxFive.Twin
variable {m : Twin} {l γ a c : ℝ} {π : Equiv.Perm (Fin 5)}

namespace EqDC

lemma coeff (hs : m.v.s = 1 ∨ m.v.s = -1) (h : a ≠ 0) :
    ∃ B : ℝ, 0 ≠ B ∧ -m.v.s * B = a := by
  rcases hs with hs|hs
  · exact ⟨-a,(neg_ne_zero.mpr h).symm,by rw [hs]; ring⟩
  exact ⟨a,h.symm,by rw [hs]; ring⟩

lemma Ready.positive (R : Ready m l γ a c π) : 0 < m.N (Y π) ∨ 0 < m.N (-Y π) := by
  refine R.eq.germ_positive R.toData.zeroY R.u R.v ?_ ?_ ?_
  · rw [R.A,R.toData.zeroY,rel_of_nonpos le_rfl,mul_zero,add_zero]
    norm_num [Q,Y,vec]
  · rw [R.A,R.zeroN,rel_of_nonpos le_rfl,mul_zero,add_zero]
    norm_num [Q,Y,vec]
  rw [R.eq.b_on (R.toData.wz R.toData.zeroY),R.u,R.un,sub_zero]

/-- A nonzero first correction gives a germ immediately. If it vanishes,
reversing both gates gives coefficients c minus gamma and c at the two
corners. The two exceptional values are excluded on the coordinate axes. -/
lemma Ready.contradiction (R : Ready m l γ a c π) : False := by
  by_cases h : a = 0
  · subst a
    have hA : ∀ x, m.Ap x = Q π x := fun x => by rw [R.A,zero_mul,add_zero]
    rcases m.v.sign with hv|hv
    · exact R.toData.no_positive hv hA R.S
    by_cases hc : c = 0
    · subst c
      exact R.toData.no_flat hv hA R.S
    by_cases he : c = γ
    · subst c
      exact R.toData.no_gamma hv hA R.S
    have hs : m.flipBoth.u.s = 1 := R.sign
    rcases R.positive with hp|hp
    · obtain ⟨B,hB,hb⟩ := coeff (a := -γ + c) m.v.sign (by intro h; exact he (by linarith only [h]))
      exact R.eq.flip.germ_impossible hs hB (R.turnedY hp hb)
    · obtain ⟨B,hB,hb⟩ := coeff m.v.sign hc
      exact R.eq.flip.germ_impossible hs hB (R.turnedN hp hb)
  obtain ⟨B,hB,hb⟩ := coeff m.v.sign h
  rcases R.positive with hp|hp
  · exact R.eq.germ_impossible R.sign hB (R.uprightY hp hb)
  exact R.eq.germ_impossible R.sign hB (R.uprightN hp hb)

lemma Data.contradiction (D : Data m l γ π) : False := by
  obtain ⟨a,hA⟩ := D.formA
  obtain ⟨c,hS⟩ := D.formS
  have ha (x : X) (h : m.v.b x = 0) : m.Ap x = Q π x := by
    rw [hA,h,rel_of_nonpos le_rfl,mul_zero,add_zero]
  have hs (x : X) (h : m.v.b x = 0) : m.S x = P π x := by
    rw [hS,h,neg_zero,rel_of_nonpos le_rfl,mul_zero,add_zero]
  obtain ⟨hu,hv⟩ := D.tie_zero D.zeroY (by norm_num [P,Q,Y,vec]) ha hs
  have hn : m.v.b (-Y π) = 0 := by rw [map_neg,D.zeroY,neg_zero]
  obtain ⟨hu',hv'⟩ := D.tie_zero hn (by norm_num [P,Q,Y,vec]) ha hs
  exact Ready.contradiction (m := m) (π := π) (l := l) (γ := γ) (a := a) (c := c)
    ⟨D,hA,hS,hu,hv,hu',hv'⟩

end EqDC

/-- The repeated labels are exchanged when the transverse direction
points towards the first label. Only the two odd identities on the
equal-coordinate plane are used from the chart. -/
theorem EqPair.no_single_dup (h : m.EqPair 0 l) (C : Chart m.oddData) (_ha : C.α = 1)
    (he : ∀ x : X, x (C.π 4) - x (C.π 0) = γ * m.v.b x) (hg : γ ≠ 0)
    (hs : m.u.s = 1) (hA : ∀ x : X, m.v.b x = 0 → m.L x = x (C.π 2) + x (C.π 3))
    (hS : ∀ x : X, m.v.b x = 0 → m.LS x = x (C.π 4) + x (C.π 1)) : False := by
  rcases lt_or_gt_of_ne hg with hn|hp
  · let ρ := (Equiv.swap (0 : Fin 5) 4).trans C.π
    refine EqDC.Data.contradiction (m := m) (l := l) (γ := -γ) (π := ρ)
      ⟨h,neg_pos.mpr hn,?_,hs,hA,?_⟩
    · intro x
      change x (C.π 0) - x (C.π 4) = -γ * m.v.b x
      rw [neg_mul,← he,neg_sub]
    · intro x hx
      change m.LS x = x (C.π 0) + x (C.π 1)
      rw [hS x hx,sub_eq_zero.mp ((he x).trans (by rw [hx,mul_zero]))]
  exact EqDC.Data.contradiction (m := m) (l := l) (γ := γ) (π := C.π)
    ⟨h,hp,he,hs,hA,hS⟩

end MaxFive.Twin
end
end

/- EqualRepeat -/
section
noncomputable section
open Filter Finset
open scoped Topology
namespace MaxFive.Twin

namespace CopyRow
variable {m : Twin} {k l : ℝ} (D : CopyRow m)

lemma flat_axis (h : m.EqPair 0 l) (hp : 0 < D.p)
    (he : D.p = D.r) (ht : D.hi = D.r) (hb : D.lo = 0) : False := by
  obtain ⟨hu,γ,hg,hg'⟩ := D.flat_zero h he ht hb hp
  have hw (x : X) (hx : m.v.b x = 0) : m.u.w x = 0 := by
    rw [h.dec,hx,mul_zero,zero_mul,sub_zero]
  exact h.no_single_dup D.chart rfl hg' hg hu
    (fun x hx => (D.flat_forms h he ht hb x (hw x hx)).1)
    (fun x hx => (D.flat_forms h he ht hb x (hw x hx)).2.1)

theorem flat (h : m.EqPair k l) (hp : 0 < D.p) (hs : D.p ≤ D.r) : False := by
  obtain ⟨he,ht,hb⟩ := D.positive_case h hp hs
  rcases h.ku.eq_or_lt with hz|hk
  · subst k
    exact D.flat_axis h hp he ht hb
  rcases h.kv.eq_or_lt with hz|hl
  · subst l
    exact (D.exchange h).flat_axis h.swap hp he
      (by rw [exchange_hi,exchange_r,ht]) (by rw [exchange_lo,hb])
  exact D.flat_both h hk hl he ht hb (D.flat_A h he ht (hp.trans_le hs))

theorem ordered (h : m.EqPair k l) (hp : 0 < D.r) (hs : D.p ≤ D.r) : False := by
  rcases lt_or_gt_of_ne (D.nz h).1 with hn|ha
  · exact D.wide h hn hp
  exact D.flat h ha hs

theorem sorted_row (h : m.EqPair k l) (hs : D.p ≤ D.r) : False := by
  rcases lt_or_gt_of_ne (D.nz h).2 with hn|ha
  · exact D.flip.reflect.ordered h.flip
      (by rw [reflect_r,flip_p]; exact neg_pos.mpr (hs.trans_lt hn))
      (by rw [reflect_p,reflect_r,flip_p,flip_r]; exact neg_le_neg hs)
  exact D.ordered h ha hs

end CopyRow

theorem EqPair.no_repeat {m : Twin} {k l : ℝ} (h : m.EqPair k l) (C : Chart m.oddData)
    (ha : C.α = 1) (ha' : m.u.w C.A ≠ 0) (hb' : m.u.w C.B ≠ 0) : False := by
  obtain ⟨D⟩ := CopyRow.of_chart h C ha ha' hb'
  rcases le_total D.p D.r with hs|hs
  · exact D.sorted_row h hs
  exact D.reflect.sorted_row h hs

end MaxFive.Twin
end
end

/- EqualMain -/
section
noncomputable section
namespace MaxFive.Twin
variable {m : Twin} {k l : ℝ}

theorem EqReg.no_good (R : m.EqReg) (h : m.EqPair k l) (g : R.Good) : False := by
  obtain ⟨n,a,b,π,h',hu,hv,hz,hL,hS⟩ := R.mixed_case h g
  exact h'.no_mixed π hu hv hz hL (congrFun hS)

namespace EqPair
variable (h : m.EqPair k l)
include h

theorem no_regular (hl : 0 < l) (R : m.EqReg) : False := by
  rcases lt_or_eq_of_le h.ku with hk | hk
  · exact R.no_good h (R.global_odd h hk hl)
  subst k
  exact R.no_good h (R.axis_odd h)

theorem no_second_pos (hl : 0 < l) : False := by
  obtain ⟨C⟩ := m.oddData.exists_chart
  by_cases hz : m.u.w C.Z = 0
  · exact h.no_degenerate C hz
  rcases lt_or_eq_of_le C.alpha_le_one with ha|ha
  · rcases h.regular C ha hz with hr|hr
    · exact hr.elim (h.no_regular hl)
    exact hr.elim (h.flip.no_regular hl)
  by_cases hA : m.u.w C.A = 0
  · exact h.no_degenerate (dupChart C ha) (dupChart_zero C ha hA)
  have hB : m.u.w C.B ≠ 0 := by
    rw [C.B_eq,map_smul,smul_eq_mul]
    exact mul_ne_zero (by norm_num) hz
  exact h.no_repeat C ha hA hB

theorem impossible : False := by
  rcases lt_or_eq_of_le h.kv with hl | hl
  · exact h.no_second_pos hl
  exact h.swap.no_second_pos (by linarith only [hl,h.pos])

end EqPair

theorem Equal.impossible (h : m.Equal) : False := by
  obtain ⟨_,_,hp⟩ := h.normalize
  exact hp.impossible

end MaxFive.Twin
end
end

/- ParInteriorJets -/
section
noncomputable section
namespace MaxFive.Twin.Field

variable {m : Twin} {l t r B : ℝ} {z x y : X} (F : m.Field m.W)

lemma par_plus (h : m.ParBase l t r) (k : F.Good z) (hz : m.v.g z = 0) (y : X) :
    peakJet z y = F.ap z y + relJet (m.u.g z) (F.u.d z y) +
      m.v.s * rel (F.v.d z y) - F.t.loss z y := by
  have e := Jet.peak5 z
  rw [show peak5 = _ from funext m.plus] at e
  have j := e.unique ((((F.ap_jet k).add
    ((F.u.jet k.u).rectify.mul m.u.s)).add
      (((F.v.jet k.v).rel_of_zero hz).mul m.v.s)).sub (F.t.loss_jet k.t))
  simpa only [h.sign,one_mul] using congrFun j y

lemma par_minus (h : m.ParBase l t r) (k : F.Good z) (hz : m.v.g z = 0) (y : X) :
    peakJet z y = F.am z y + relJet (m.u.g z) (F.u.d z y - m.u.delta y) +
      m.v.s * rel (F.v.d z y - m.v.delta y) + F.n.loss z y := by
  have e := Jet.peak5 z
  rw [show peak5 = _ from funext m.minus] at e
  have u : Jet m.u.minus.g z (fun w => F.u.d z w - m.u.delta w) :=
    (F.u.jet k.u).sub (.lin _)
  have j := e.unique ((((F.am_jet k).add (u.rectify.mul m.u.s)).add
      (PairGate.jetMinus (F.v.jet k.v) hz (h.vw_zero k.mem))).add (F.n.loss_jet k.n))
  simpa only [h.sign,one_mul,m.u.minus_eq _ (h.uw_zero k.mem)] using congrFun j y

lemma bit_plus (h : m.ParBase l t r) (k : F.AtBit z B) (y : X) :
    peakJet z y = F.ap z y + B * F.u.d z y +
      m.v.s * rel (F.v.d z y) - F.t.loss z y := by
  rw [F.par_plus h k.good k.zero,k.bit.rectify]

lemma bit_minus (h : m.ParBase l t r) (k : F.AtBit z B) (y : X) :
    peakJet z y = F.am z y + B * (F.u.d z y - m.u.delta y) +
      m.v.s * rel (F.v.d z y - m.v.delta y) + F.n.loss z y := by
  rw [F.par_minus h k.good k.zero,k.bit.rectify]

lemma par_p_nonneg (h : m.ParBase l t r) (k : F.Good z) (y : X) : 0 ≤ F.t.loss z y :=
  F.t.loss_nonneg (h.nonneg k.mem).1 y

lemma par_q_nonneg (h : m.ParBase l t r) (k : F.Good z) (y : X) : 0 ≤ F.n.loss z y :=
  F.n.loss_nonneg (h.nonneg k.mem).2 y

lemma par_nonneg (h : m.ParBase l t r) (k : F.Good z) (y : X) : 0 ≤ F.total z y :=
  by exact add_nonneg (F.par_p_nonneg h k y) (F.par_q_nonneg h k y)

lemma par_ap_sub (k : F.Good z) (y : X) : F.ap z y - F.am z y = m.D y := by
  have e : Jet (fun w => m.Ap w - m.Am w) z (fun w => F.ap z w - F.am z w) :=
    (F.ap_jet k).sub (F.am_jet k)
  rw [funext m.sub_eq] at e
  exact congrFun (e.unique (.lin m.D)) y

def parK (y : X) :=
  F.n.K y - F.t.K y - m.e * m.u.s * F.u.K y - m.f * m.v.s * F.v.K y

lemma par_ap_sum (z y : X) : F.ap z y + F.ap z (-y) = 2 * F.parK y := by
  simp only [ap,parK,map_neg]
  linear_combination F.n.d_sum z y - F.t.d_sum z y -
    m.e * m.u.s * F.u.d_sum z y - m.f * m.v.s * F.v.d_sum z y

lemma par_am_sum (z y : X) : F.am z y + F.am z (-y) = 2 * F.parK y := by
  simp only [am,parK,map_neg]
  linear_combination F.n.d_sum z y - F.t.d_sum z y -
    m.e * m.u.s * F.u.d_sum z y - m.f * m.v.s * F.v.d_sum z y

lemma bit_plus_sum (h : m.ParBase l t r) (k : F.AtBit z B) (y : X) :
    peakJet z y + peakJet z (-y) = 2 * (F.parK y + B*F.u.K y) +
      m.v.s * (rel (F.v.d z y) + rel (F.v.d z (-y))) - (F.t.loss z y + F.t.loss z (-y)) := by
  rw [F.bit_plus h k,F.bit_plus h k]
  linear_combination F.par_ap_sum z y + B * F.u.d_sum z y

lemma bit_minus_sum (h : m.ParBase l t r) (k : F.AtBit z B) (y : X) :
    peakJet z y + peakJet z (-y) = 2 * (F.parK y + B*F.u.K y) +
      m.v.s * (rel (F.v.d z y - m.v.delta y) + rel (F.v.d z (-y) - m.v.delta (-y))) +
      (F.n.loss z y + F.n.loss z (-y)) := by
  rw [F.bit_minus h k,F.bit_minus h k,map_neg]
  linear_combination F.par_am_sum z y + B * F.u.d_sum z y

lemma par_vP (h : m.ParBase l t r) (hy : m.v.b y = 1) :
    F.v.P y = (1 + m.v.s * r) / 2 := by
  have e := m.v.b_apply y
  change m.v.b y = m.v.g y - (m.v.g (-y) - m.v.delta (-y)) at e
  rw [map_neg,h.delta_v,hy,mul_one] at e
  linarith only [e,F.v.core.odd y]

lemma par_vd (h : m.ParBase l t r) (hy : m.v.b y = 1) (z : X) :
    F.v.d z y = F.v.K y + (1 + m.v.s*r)/2 + F.v.Q z y := by
  rw [Profile.d,F.par_vP h hy]

lemma par_vd_neg (h : m.ParBase l t r) (hy : m.v.b y = 1) (z : X) :
    F.v.d z (-y) = F.v.K y - (1 + m.v.s*r)/2 - F.v.Q z y := by
  rw [F.v.d_neg,F.par_vP h hy]

lemma par_vminus (h : m.ParBase l t r) (hy : m.v.b y = 1) (z : X) :
    F.v.d z y - m.v.delta y = F.v.K y + (1 - m.v.s*r)/2 + F.v.Q z y := by
  rw [F.par_vd h hy,h.delta_v,hy]
  ring

lemma par_vminus_neg (h : m.ParBase l t r) (hy : m.v.b y = 1) (z : X) :
    F.v.d z (-y) - m.v.delta (-y) = F.v.K y - (1 - m.v.s*r)/2 - F.v.Q z y := by
  rw [F.par_vd_neg h hy,map_neg,h.delta_v,hy]
  ring

lemma par_balance (h : m.ParBase l t r) (k : F.Good z) (hz : m.v.g z = 0) (y : X) :
    F.total z y = -(t * m.v.b y) +
      (relJet (m.u.g z) (F.u.d z y) - relJet (m.u.g z) (F.u.d z y - m.u.delta y)) +
      m.v.s * (rel (F.v.d z y) - rel (F.v.d z y - m.v.delta y)) := by
  have e := F.par_ap_sub k y
  rw [h.D] at e
  rw [total]
  linear_combination F.par_plus h k hz y - F.par_minus h k hz y + e

lemma bit_balance (h : m.ParBase l t r) (k : F.AtBit z B) (y : X) :
    F.total z y = -(t-l*B) * m.v.b y +
      m.v.s * (rel (F.v.d z y) - rel (F.v.d z y - m.v.delta y)) := by
  rw [F.par_balance h k.good k.zero,k.bit.rectify,k.bit.rectify,h.delta_u]
  ring

lemma zero_balance (h : m.ParBase 0 t r) (k : F.Good z) (hz : m.v.g z = 0) (y : X) :
    F.total z y = -t * m.v.b y +
      m.v.s * (rel (F.v.d z y) - rel (F.v.d z y - m.v.delta y)) := by
  rw [F.par_balance h k hz,h.delta_u,zero_mul,sub_zero,sub_self,add_zero,neg_mul]

end MaxFive.Twin.Field
end
end

/- ParInteriorJet -/
section
noncomputable section
namespace MaxFive.Twin

namespace ParSlope

def rise (r x : ℝ) := rel x - rel (x-r)

lemma rise_pos {r x : ℝ} (h : 0 < rise r x) : 0 < x := by
  by_contra! e
  rw [rise,rel_of_nonpos e] at h
  linarith only [h,rel_nonneg (x-r)]

lemma rise_lt {r x : ℝ} (hr : 0 < r) (h : rise r x < r) : x < r := by
  by_contra! e
  rw [rise,rel_of_nonneg (hr.le.trans e),rel_of_nonneg (sub_nonneg.mpr e)] at h
  linarith only [h]

lemma rise_min {r x : ℝ} (hx : 0 < x) : rise r x = min r x := by
  rw [rise,rel_of_nonneg hx.le]
  rcases le_total r x with h|h
  · rw [rel_of_nonneg (sub_nonneg.mpr h),min_eq_left h]
    ring
  · rw [rel_of_nonpos (sub_nonpos.mpr h),min_eq_right h,sub_zero]

lemma rise_rel {r x : ℝ} (hx : x < r) : rise r x = rel x := by
  rw [rise,rel_of_nonpos (sub_nonpos.mpr hx.le),sub_zero]

lemma weak_bound (g d l : ℝ) :
    relJet g d - relJet g (d-l) ≤ rel l := by
  rcases lt_trichotomy g 0 with h|h|h
  · rw [relJet_neg h,relJet_neg h,sub_zero]
    exact rel_nonneg _
  · rw [h,relJet_zero,relJet_zero]
    simpa only [sub_sub_cancel] using rel_sub_le_rel_sub d (d-l)
  · rw [relJet_pos h,relJet_pos h,sub_sub_cancel]
    exact le_rel _

end ParSlope

namespace Field

open ParSlope
variable {m : Twin} {l t r B H : ℝ} {z x y : X} (F : m.Field m.W)

def parX (r : ℝ) (z y : X) := 1/2 + r/2 + F.v.K y + F.v.Q z y
def parY (r : ℝ) (z y : X) := -1/2 + r/2 + F.v.K y - F.v.Q z y

lemma par_rise (h : m.ParBase l t r) (hy : m.v.b y = 1) (z : X) :
    m.v.s * (rel (F.v.d z y) - rel (F.v.d z y - m.v.delta y)) = rise r (F.parX r z y) := by
  rw [F.par_vminus h hy,F.par_vd h hy,rise,parX]
  rcases m.v.sign with e|e
  · rw [e,one_mul,one_mul]
    congr 2 <;> ring
  rw [e,neg_one_mul,neg_one_mul,neg_sub]
  congr 2 <;> ring

lemma par_fall (h : m.ParBase l t r) (hy : m.v.b y = 1) (z : X) :
    m.v.s * (rel (F.v.d z (-y)) - rel (F.v.d z (-y) - m.v.delta (-y))) =
      -rise r (F.parY r z y) := by
  rw [F.par_vminus_neg h hy,F.par_vd_neg h hy,rise,parY,neg_sub]
  rcases m.v.sign with e|e
  · rw [e,one_mul,one_mul]
    congr 2 <;> ring
  rw [e,neg_one_mul,neg_one_mul,neg_sub]
  congr 2 <;> ring

lemma par_switch (h : m.ParRange l t r) (k : F.Good z) (hy : m.v.b y = 1) :
    0 < F.parX r z y ∧ F.parY r z y < r := by
  have he := F.par_nonneg h.toParBase k y
  have hn := F.par_nonneg h.toParBase k (-y)
  rw [F.par_balance h.toParBase k (h.zero z k.mem),F.par_rise h.toParBase hy,
    h.delta_u,hy,mul_one,mul_one] at he
  rw [F.par_balance h.toParBase k (h.zero z k.mem),F.par_fall h.toParBase hy,
    h.delta_u,map_neg,hy,mul_neg_one,mul_neg_one] at hn
  have h₁ : rel l < t := max_lt h.lo (by linarith only [h.lo'])
  have h₂ : rel (-l) < r-t := max_lt (sub_pos.mpr h.hi) (by linarith only [h.hi'])
  constructor
  · apply rise_pos
    linarith only [he,h₁,weak_bound (m.u.g z) (F.u.d z y) l]
  · apply rise_lt h.pos
    linarith only [hn,h₂,weak_bound (m.u.g z) (F.u.d z (-y)) (-l)]

lemma par_switch_plus (h : m.ParRange l t r) (k : F.Good z) (hy : m.v.b y = 1)
    (hs : m.v.s = 1) : 0 < F.v.d z y ∧ F.v.d z (-y) < 0 := by
  obtain ⟨a,b⟩ := F.par_switch h k hy
  rw [F.par_vd h.toParBase hy,F.par_vd_neg h.toParBase hy,hs,one_mul]
  rw [parX] at a
  rw [parY] at b
  constructor <;> linarith only [a,b]

lemma par_switch_minus (h : m.ParRange l t r) (k : F.Good z) (hy : m.v.b y = 1)
    (hs : m.v.s = -1) :
    0 < F.v.d z y - m.v.delta y ∧ F.v.d z (-y) - m.v.delta (-y) < 0 := by
  obtain ⟨a,b⟩ := F.par_switch h k hy
  rw [F.par_vminus h.toParBase hy,F.par_vminus_neg h.toParBase hy,hs,neg_one_mul]
  rw [parX] at a
  rw [parY] at b
  constructor <;> linarith only [a,b]

def PairBalance (H : ℝ) (z : X) :=
  ∀ y : X, F.total z y = -H * m.v.b y +
    m.v.s * (rel (F.v.d z y) - rel (F.v.d z y - m.v.delta y))

lemma balance_pair (h : m.ParBase l t r) (k : F.Good z) (hy : m.v.b y = 1)
    (e : F.PairBalance H z) (ha : 0 < H) (hb : H < r) :
    F.total z y = min r (1/2 + r/2 + F.v.K y + F.v.Q z y) - H ∧
    F.total z (-y) = min 0 (1/2 - r/2 - F.v.K y + F.v.Q z y) + H := by
  have hp := e y
  have hn := e (-y)
  rw [hy,mul_one,F.par_rise h hy] at hp
  rw [map_neg,hy,mul_neg_one,neg_neg,F.par_fall h hy] at hn
  have hx : 0 < F.parX r z y :=
    rise_pos (by linarith only [F.par_nonneg h k y,hp,ha])
  have hw : F.parY r z y < r :=
    rise_lt h.pos (by linarith only [F.par_nonneg h k (-y),hn,hb])
  rw [rise_min hx] at hp
  rw [rise_rel hw] at hn
  refine ⟨?_,?_⟩
  · rw [hp,parX,sub_eq_add_neg,add_comm]
  · have eq : 1/2 - r/2 - F.v.K y + F.v.Q z y = -F.parY r z y := by
      rw [parY]
      ring
    rw [hn,eq,min_zero_rel,neg_neg,add_comm]

lemma par_total (h : m.ParBase l t r) (k : F.AtBit z B) (hy : m.v.b y = 1)
    (ha : 0 < t-l*B) (hb : t-l*B < r) :
    F.total z y = min r (1/2 + r/2 + F.v.K y + F.v.Q z y) - (t-l*B) ∧
    F.total z (-y) = min 0 (1/2 - r/2 - F.v.K y + F.v.Q z y) + (t-l*B) :=
  F.balance_pair h k.good hy (F.bit_balance h k) ha hb

lemma par_total0 (h : m.ParRange 0 t r) (k : F.Good z) (hy : m.v.b y = 1) :
    F.total z y = min r (1/2 + r/2 + F.v.K y + F.v.Q z y) - t ∧
    F.total z (-y) = min 0 (1/2 - r/2 - F.v.K y + F.v.Q z y) + t :=
  F.balance_pair h.toParBase k hy (F.zero_balance h.toParBase k (h.zero z k.mem)) h.lo h.hi

end Field
end MaxFive.Twin
end
end

/- ParInteriorSlope -/
section
noncomputable section
namespace MaxFive

namespace Profile
variable {W : Submodule ℝ X} {f : X → ℝ} (p : Profile W f) {z x y : X}

lemma d_reverse_eq (hz : GeneralPoint W p.S z) (hx : GeneralPoint W p.S x)
    (he : p.d z y = p.d x y) : p.d (-z) y = p.d (-x) y := by
  linarith only [he,p.d_pair hz y,p.d_pair hx y]

lemma d_opposite_eq (he : p.d z y = p.d x y) : p.d z (-y) = p.d x (-y) := by
  linarith only [he,p.d_sum z y,p.d_sum x y]

lemma d_of_loss (hz : 0 ≤ f z) (hx : 0 ≤ f x)
    (he : p.loss z y = p.loss x y) (hn : p.loss z (-y) = p.loss x (-y))
    (h : 0 < p.loss z y ∨ 0 < p.loss z (-y)) : p.d z y = p.d x y := by
  rcases h with h|h
  · linarith only [he,(p.loss_pos hz h).2,(p.loss_pos hx (h.trans_eq he)).2]
  · linarith only [hn,(p.loss_pos hz h).2,(p.loss_pos hx (h.trans_eq hn)).2,
      p.d_sum z y,p.d_sum x y]

lemma loss_of_d (hz : f z = 0) (hx : f x = 0) (e : p.d z y = p.d x y) :
    p.loss z y = p.loss x y ∧ p.loss z (-y) = p.loss x (-y) := by
  rw [p.loss_at hz,p.loss_at hx,p.loss_at hz,p.loss_at hx,e,p.d_opposite_eq e]
  exact ⟨rfl,rfl⟩

end Profile

namespace Twin.ParSlope

structure Report (r H K q u v : ℝ) : Prop where
  lo : 0 < H
  hi : H < r
  pos : 0 ≤ u
  neg : 0 ≤ v
  up : u = min r (1/2 + r/2 + K + q) - H
  dn : v = min 0 (1/2 - r/2 - K + q) + H

namespace Report
variable {r H K q u v q' u' v' c : ℝ}
variable (h : Report r H K q u v) (h' : Report r H K q' u' v')

include h

lemma dry (hu : u = 0) (hv : v = 0) : K = H - r/2 ∧ q = -1/2 := by
  have h₁ := h.up
  have h₂ := h.dn
  rw [min_eq_right (by
    by_contra! e
    rw [min_eq_left e.le] at h₁
    linarith only [h₁,hu,h.hi] : 1/2 + r/2 + K + q ≤ r)] at h₁
  rw [min_eq_right (by
    by_contra! e
    rw [min_eq_left e.le] at h₂
    linarith only [h₂,hv,h.lo] : 1/2 - r/2 - K + q ≤ 0)] at h₂
  constructor <;> linarith only [hu,hv,h₁,h₂]

lemma bounds : u ≤ r-H ∧ v ≤ H ∧ H ≤ 1/2 + r/2 + K + q ∧
    0 ≤ 1/2 - r/2 - K + q + H := by
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [h.up,min_le_left r (1/2 + r/2 + K + q)]
  · linarith only [h.dn,min_le_left (0 : ℝ) (1/2 - r/2 - K + q)]
  · linarith only [h.up,h.pos,min_le_right r (1/2 + r/2 + K + q)]
  · linarith only [h.dn,h.neg,min_le_right (0 : ℝ) (1/2 - r/2 - K + q)]

lemma strict : 0 < 1/2 + r/2 + K + q ∧ 0 < 1/2 + r/2 - K + q := by
  obtain ⟨_,_,e,f⟩ := h.bounds
  constructor <;> linarith only [e,f,h.lo,h.hi]

lemma full (hu : u = r-H) (hv : v = H) :
    r ≤ 1/2 + r/2 + K + q ∧ 0 ≤ 1/2 - r/2 - K + q := by
  constructor
  · linarith only [h.up,hu,min_le_right r (1/2 + r/2 + K + q)]
  · linarith only [h.dn,hv,min_le_right (0 : ℝ) (1/2 - r/2 - K + q)]

include h'

lemma order (e : q ≤ q') : u ≤ u' ∧ v ≤ v' := by
  have h₁ : min r (1/2+r/2+K+q) ≤ min r (1/2+r/2+K+q') :=
    min_le_min le_rfl (by linarith only [e])
  have h₂ : min 0 (1/2-r/2-K+q) ≤ min 0 (1/2-r/2-K+q') :=
    min_le_min le_rfl (by linarith only [e])
  constructor <;> linarith only [h₁,h₂,h.up,h.dn,h'.up,h'.dn]

lemma larger (e : q < q') : 0 < u' ∧ 0 < v' := by
  obtain ⟨_,_,a,b⟩ := h.bounds
  rw [h'.up,h'.dn]
  constructor
  · exact sub_pos.mpr (lt_min h.hi (by linarith only [a,e]))
  have hneg := lt_min (neg_lt_zero.mpr h.lo)
    (by linarith only [b,e] : -H < 1/2-r/2-K+q')
  linarith only [hneg]

lemma fixed_le (e : q ≤ q') (h₀ : c ≤ u+v)
    (h₁ : 0 < u' → 0 < v' → u'+v' = c) : u = u' ∧ v = v' := by
  rcases lt_or_eq_of_le e with a|a
  · obtain ⟨b,d⟩ := h.larger h' a
    obtain ⟨u₀,v₀⟩ := h.order h' e
    have hs := h₁ b d
    constructor <;> linarith only [h₀,hs,u₀,v₀]
  rw [h.up,h.dn,h'.up,h'.dn,a]
  exact ⟨rfl,rfl⟩

lemma fixed (h₀ : c ≤ u+v) (h₁ : 0 < u → 0 < v → u+v = c)
    (h₂ : c ≤ u'+v') (h₃ : 0 < u' → 0 < v' → u'+v' = c) :
    u = u' ∧ v = v' := by
  rcases le_total q q' with e|e
  · exact h.fixed_le h' e h₀ h₃
  obtain ⟨a,b⟩ := h'.fixed_le h e h₂ h₁
  exact ⟨a.symm,b.symm⟩

lemma full_of_lt (e : q < q') (hu : u = u') (hv : v = v') :
    u = r-H ∧ v = H := by
  have h₁ : min r (1/2+r/2+K+q) = min r (1/2+r/2+K+q') := by
    linarith only [h.up,h'.up,hu]
  have h₂ : min 0 (1/2-r/2-K+q) = min 0 (1/2-r/2-K+q') := by
    linarith only [h.dn,h'.dn,hv]
  have hu' := h.up
  have hv' := h.dn
  constructor
  · by_contra hn
    have p : 1/2 + r/2 + K + q < r := by
      by_contra! a
      rw [min_eq_left a] at hu'
      exact hn hu'
    have a := lt_min p (by linarith only [e] : 1/2+r/2+K+q < 1/2+r/2+K+q')
    rw [min_eq_right p.le] at h₁
    exact a.ne h₁
  · by_contra hn
    have p : 1/2 - r/2 - K + q < 0 := by
      by_contra! a
      rw [min_eq_left a,zero_add] at hv'
      exact hn hv'
    have a := lt_min p (by linarith only [e] : 1/2-r/2-K+q < 1/2-r/2-K+q')
    rw [min_eq_right p.le] at h₂
    exact a.ne h₂

lemma eq_or_full (hu : u = u') (hv : v = v') : q = q' ∨ (u = r-H ∧ v = H) := by
  rcases lt_trichotomy q q' with e|e|e
  · exact .inr (h.full_of_lt h' e hu hv)
  · exact .inl e
  obtain ⟨a,b⟩ := h'.full_of_lt h e hu.symm hv.symm
  exact .inr ⟨hu.trans a,hv.trans b⟩

end Report
end Twin.ParSlope
end MaxFive
end
end

/- ParInteriorFixed -/
section
noncomputable section
namespace MaxFive.Twin.Field
open ParSlope

variable {m : Twin} {l t r B H : ℝ} {z x y : X} (F : m.Field m.W)

lemma par_report (h : m.ParBase l t r) (k : F.AtBit z B) (hy : m.v.b y = 1)
    (ha : 0 < t-l*B) (hb : t-l*B < r) :
    Report r (t-l*B) (F.v.K y) (F.v.Q z y) (F.total z y) (F.total z (-y)) := by
  obtain ⟨u,v⟩ := F.par_total h k hy ha hb
  exact ⟨ha,hb,F.par_nonneg h k.good y,F.par_nonneg h k.good (-y),u,v⟩

lemma par_report0 (h : m.ParRange 0 t r) (k : F.Good z) (hy : m.v.b y = 1) :
    Report r t (F.v.K y) (F.v.Q z y) (F.total z y) (F.total z (-y)) := by
  obtain ⟨u,v⟩ := F.par_total0 h k hy
  exact ⟨h.lo,h.hi,F.par_nonneg h.toParBase k y,F.par_nonneg h.toParBase k (-y),u,v⟩

lemma par_dry (h : m.ParBase l t r) (k : F.AtBit z B) (hy : m.v.b y = 1)
    (ha : 0 < t-l*B) (hb : t-l*B < r) (hp : F.total z y = 0) (hn : F.total z (-y) = 0) :
    F.v.K y = t-l*B-r/2 ∧ F.v.Q z y = -1/2 :=
  (F.par_report h k hy ha hb).dry hp hn

lemma dry_of_both (h : m.ParBase l t r) (k : F.AtBit z B) (hy : m.v.b y = 1)
    (ha : 0 < t-l*B) (hb : t-l*B < r) (hn : 0 < m.N z) (ht : 0 < m.T z) :
    F.v.K y = t-l*B-r/2 ∧ F.v.Q z y = -1/2 := by
  apply F.par_dry h k hy ha hb <;> rw [total,F.t.loss_zero ht,F.n.loss_zero hn,add_zero]

lemma par_report_p (e : Report r H (F.v.K y) (F.v.Q z y) (F.total z y) (F.total z (-y)))
    (hn : 0 < m.N z) :
    Report r H (F.v.K y) (F.v.Q z y) (F.t.loss z y) (F.t.loss z (-y)) := by
  simpa only [total,F.n.loss_zero hn,add_zero] using e

lemma par_report_q (e : Report r H (F.v.K y) (F.v.Q z y) (F.total z y) (F.total z (-y)))
    (ht : 0 < m.T z) :
    Report r H (F.v.K y) (F.v.Q z y) (F.n.loss z y) (F.n.loss z (-y)) := by
  simpa only [total,F.t.loss_zero ht,zero_add] using e

lemma fixed_p_pair (e : Report r H (F.v.K y) (F.v.Q z y) (F.total z y) (F.total z (-y)))
    (e' : Report r H (F.v.K y) (F.v.Q x y) (F.total x y) (F.total x (-y)))
    (hn : 0 < m.N z) (ht : m.T z = 0) (hn' : 0 < m.N x) (ht' : m.T x = 0) :
    F.t.loss z y = F.t.loss x y ∧ F.t.loss z (-y) = F.t.loss x (-y) :=
  (F.par_report_p e hn).fixed (F.par_report_p e' hn')
    (F.t.loss_pair_min ht y) (fun a b => F.t.loss_pair_eq ht.ge a b)
    (F.t.loss_pair_min ht' y) (fun a b => F.t.loss_pair_eq ht'.ge a b)

lemma fixed_q_pair (e : Report r H (F.v.K y) (F.v.Q z y) (F.total z y) (F.total z (-y)))
    (e' : Report r H (F.v.K y) (F.v.Q x y) (F.total x y) (F.total x (-y)))
    (ht : 0 < m.T z) (hn : m.N z = 0) (ht' : 0 < m.T x) (hn' : m.N x = 0) :
    F.n.loss z y = F.n.loss x y ∧ F.n.loss z (-y) = F.n.loss x (-y) :=
  (F.par_report_q e ht).fixed (F.par_report_q e' ht')
    (F.n.loss_pair_min hn y) (fun a b => F.n.loss_pair_eq hn.ge a b)
    (F.n.loss_pair_min hn' y) (fun a b => F.n.loss_pair_eq hn'.ge a b)

lemma fixed_p0 (h : m.ParRange 0 t r) (k : F.Good z) (hy : m.v.b y = 1)
    (k' : F.Good x) (hn : 0 < m.N z) (ht : m.T z = 0) (hn' : 0 < m.N x) (ht' : m.T x = 0) :
    F.t.loss z y = F.t.loss x y ∧ F.t.loss z (-y) = F.t.loss x (-y) :=
  F.fixed_p_pair (F.par_report0 h k hy) (F.par_report0 h k' hy) hn ht hn' ht'

lemma fixed_q0 (h : m.ParRange 0 t r) (k : F.Good z) (hy : m.v.b y = 1)
    (k' : F.Good x) (ht : 0 < m.T z) (hn : m.N z = 0) (ht' : 0 < m.T x) (hn' : m.N x = 0) :
    F.n.loss z y = F.n.loss x y ∧ F.n.loss z (-y) = F.n.loss x (-y) :=
  F.fixed_q_pair (F.par_report0 h k hy) (F.par_report0 h k' hy) ht hn ht' hn'

lemma fixed_p (h : m.ParBase l t r) (k : F.AtBit z B) (k' : F.AtBit x B)
    (hy : m.v.b y = 1) (ha : 0 < t-l*B) (hb : t-l*B < r)
    (hn : 0 < m.N z) (ht : m.T z = 0) (hn' : 0 < m.N x) (ht' : m.T x = 0) :
    F.t.loss z y = F.t.loss x y ∧ F.t.loss z (-y) = F.t.loss x (-y) :=
  F.fixed_p_pair (F.par_report h k hy ha hb) (F.par_report h k' hy ha hb) hn ht hn' ht'

lemma fixed_q (h : m.ParBase l t r) (k : F.AtBit z B) (k' : F.AtBit x B)
    (hy : m.v.b y = 1) (ha : 0 < t-l*B) (hb : t-l*B < r)
    (ht : 0 < m.T z) (hn : m.N z = 0) (ht' : 0 < m.T x) (hn' : m.N x = 0) :
    F.n.loss z y = F.n.loss x y ∧ F.n.loss z (-y) = F.n.loss x (-y) :=
  F.fixed_q_pair (F.par_report h k hy ha hb) (F.par_report h k' hy ha hb) ht hn ht' hn'

lemma full_linear (h : m.ParBase l t r) (hy : m.v.b y = 1)
    (he : r ≤ 1/2 + r/2 + F.v.K y + F.v.Q z y ∧ 0 ≤ 1/2 - r/2 - F.v.K y + F.v.Q z y) :
    0 ≤ F.v.d z y ∧ F.v.d z (-y) ≤ 0 ∧
    0 ≤ F.v.d z y - m.v.delta y ∧ F.v.d z (-y) - m.v.delta (-y) ≤ 0 := by
  rw [F.par_vminus h hy,F.par_vminus_neg h hy,F.par_vd h hy,F.par_vd_neg h hy]
  rcases m.v.sign with hs|hs <;> rw [hs] <;> refine ⟨?_,?_,?_,?_⟩ <;>
    linarith only [he.1,he.2,h.pos]

lemma fixed_Q_of_N (h : m.ParBase l t r) (k : F.AtBit z B) (k' : F.AtBit x B)
    (hy : m.v.b y = 1) (ha : 0 < t-l*B) (hb : t-l*B < r)
    (hn : 0 < m.N z) (ht : m.T z = 0) (hn' : 0 < m.N x) (ht' : m.T x = 0)
    (he : peakJet z y + peakJet z (-y) = peakJet x y + peakJet x (-y)) :
    F.v.Q z y = F.v.Q x y := by
  have e := F.par_report_p (F.par_report h k hy ha hb) hn
  have e' := F.par_report_p (F.par_report h k' hy ha hb) hn'
  obtain ⟨p,q⟩ := F.fixed_p h k k' hy ha hb hn ht hn' ht'
  rcases e.eq_or_full e' p q with hq|⟨a,b⟩
  · exact hq
  obtain ⟨_,_,i,j⟩ := F.full_linear h hy (e.full a b)
  obtain ⟨_,_,i',j'⟩ := F.full_linear h hy (e'.full (p.symm.trans a) (q.symm.trans b))
  rw [F.bit_minus_sum h k,F.bit_minus_sum h k',F.n.loss_zero hn,F.n.loss_zero hn,
      F.n.loss_zero hn',F.n.loss_zero hn',rel_of_nonneg i,rel_of_nonpos j,rel_of_nonneg i',
      rel_of_nonpos j',F.par_vminus h hy,F.par_vminus h hy] at he
  rcases m.v.sign with hs|hs <;> rw [hs] at he <;> linarith only [he]

lemma fixed_Q_of_T (h : m.ParBase l t r) (k : F.AtBit z B) (k' : F.AtBit x B)
    (hy : m.v.b y = 1) (ha : 0 < t-l*B) (hb : t-l*B < r)
    (ht : 0 < m.T z) (hn : m.N z = 0) (ht' : 0 < m.T x) (hn' : m.N x = 0)
    (he : peakJet z y + peakJet z (-y) = peakJet x y + peakJet x (-y)) :
    F.v.Q z y = F.v.Q x y := by
  have e := F.par_report_q (F.par_report h k hy ha hb) ht
  have e' := F.par_report_q (F.par_report h k' hy ha hb) ht'
  obtain ⟨p,q⟩ := F.fixed_q h k k' hy ha hb ht hn ht' hn'
  rcases e.eq_or_full e' p q with hq|⟨a,b⟩
  · exact hq
  obtain ⟨i,j,_⟩ := F.full_linear h hy (e.full a b)
  obtain ⟨i',j',_⟩ := F.full_linear h hy (e'.full (p.symm.trans a) (q.symm.trans b))
  rw [F.bit_plus_sum h k,F.bit_plus_sum h k',F.t.loss_zero ht,F.t.loss_zero ht,
      F.t.loss_zero ht',F.t.loss_zero ht',rel_of_nonneg i,rel_of_nonpos j,rel_of_nonneg i',
      rel_of_nonpos j',F.par_vd h hy,F.par_vd h hy] at he
  rcases m.v.sign with hs|hs <;> rw [hs] at he <;> linarith only [he]

end MaxFive.Twin.Field
end
end

/- ParInteriorPair -/
section
noncomputable section
namespace MaxFive.Twin.Field

variable {m : Twin} (F : m.Field m.W) {l t r B C b c : ℝ} {z x y : X}

structure Paired (z : X) (B C : ℝ) : Prop where
  first : F.AtBit z B
  back : F.AtBit (-z) C
  posN : 0 < m.N z
  posT : 0 < m.T (-z)

lemma nonexceptional (h : m.ParInterior l t r) (y : X) :
    ∃ B : ℝ, (B = 0 ∨ B = 1) ∧ F.v.K y ≠ t-l*B-r/2 := by
  by_cases e : F.v.K y = t-l*0-r/2
  · refine ⟨1,.inr rfl,fun k => h.ne ?_⟩
    linarith only [k,e]
  exact ⟨0,.inl rfl,e⟩

lemma zero_T (h : m.ParRange l t r) (k : F.AtBit z B) (hy : m.v.b y = 1)
    (hn : 0 < m.N z) (he : F.v.K y ≠ t-l*B-r/2) : m.T z = 0 := by
  rcases eq_or_lt_of_le (h.nonneg k.mem).1 with e|e
  · exact e.symm
  obtain ⟨a,b⟩ := h.threshold k.bit
  exact (he (F.dry_of_both h.toParBase k hy a b hn e).1).elim

lemma zero_N (h : m.ParRange l t r) (k : F.AtBit z B) (hy : m.v.b y = 1)
    (ht : 0 < m.T z) (he : F.v.K y ≠ t-l*B-r/2) : m.N z = 0 := by
  rcases eq_or_lt_of_le (h.nonneg k.mem).2 with e|e
  · exact e.symm
  obtain ⟨a,b⟩ := h.threshold k.bit
  exact (he (F.dry_of_both h.toParBase k hy a b e ht).1).elim

lemma positive_total (h : m.ParRange l t r) (k : F.AtBit z B) (hy : m.v.b y = 1)
    (he : F.v.K y ≠ t-l*B-r/2) : 0 < F.total z y ∨ 0 < F.total z (-y) := by
  by_contra! e
  obtain ⟨a,b⟩ := h.threshold k.bit
  exact he (F.par_dry h.toParBase k hy a b
    (le_antisymm e.1 (F.par_nonneg h.toParBase k.good y))
    (le_antisymm e.2 (F.par_nonneg h.toParBase k.good (-y)))).1

lemma nonex_N (h : m.ParRange l t r) (k : F.AtBit z B) (k' : F.AtBit x B)
    (hy : m.v.b y = 1) (hn : 0 < m.N z) (hn' : 0 < m.N x)
    (he : F.v.K y ≠ t-l*B-r/2)
    (hm : peakJet z y + peakJet z (-y) = peakJet x y + peakJet x (-y)) :
    F.v.Q z y = F.v.Q x y ∧ F.t.d z y = F.t.d x y := by
  have ht := F.zero_T h k hy hn he
  have ht' := F.zero_T h k' hy hn' he
  obtain ⟨a,b⟩ := h.threshold k.bit
  obtain ⟨e₁,e₂⟩ := F.fixed_p h.toParBase k k' hy a b hn ht hn' ht'
  refine ⟨F.fixed_Q_of_N h.toParBase k k' hy a b hn ht hn' ht' hm,
    F.t.d_of_loss ht.ge ht'.ge e₁ e₂ ?_⟩
  simpa only [total,F.n.loss_zero hn,add_zero] using F.positive_total h k hy he

lemma nonex_T (h : m.ParRange l t r) (k : F.AtBit z B) (k' : F.AtBit x B)
    (hy : m.v.b y = 1) (ht : 0 < m.T z) (ht' : 0 < m.T x)
    (he : F.v.K y ≠ t-l*B-r/2)
    (hm : peakJet z y + peakJet z (-y) = peakJet x y + peakJet x (-y)) :
    F.v.Q z y = F.v.Q x y ∧ F.n.d z y = F.n.d x y := by
  have hn := F.zero_N h k hy ht he
  have hn' := F.zero_N h k' hy ht' he
  obtain ⟨a,b⟩ := h.threshold k.bit
  obtain ⟨e₁,e₂⟩ := F.fixed_q h.toParBase k k' hy a b ht hn ht' hn'
  refine ⟨F.fixed_Q_of_T h.toParBase k k' hy a b ht hn ht' hn' hm,
    F.n.d_of_loss hn.ge hn'.ge e₁ e₂ ?_⟩
  simpa only [total,F.t.loss_zero ht,zero_add] using F.positive_total h k hy he

lemma Q_reverse (k : F.Good z) (k' : F.Good x) (he : F.v.Q z y = F.v.Q x y) :
    F.v.Q (-z) y = F.v.Q (-x) y := by
  rw [F.v.Q_neg k.v,F.v.Q_neg k'.v,he]

lemma Q_of_reverse (k : F.Good z) (k' : F.Good x)
    (he : F.v.Q (-z) y = F.v.Q (-x) y) : F.v.Q z y = F.v.Q x y := by
  rwa [F.v.Q_neg k.v,F.v.Q_neg k'.v,neg_inj] at he

lemma vd_eq (he : F.v.Q z y = F.v.Q x y) : F.v.d z y = F.v.d x y := by
  rw [Profile.d,Profile.d,he]

lemma total_diff (h : m.ParRange l t r) (k : F.AtBit z B) (k' : F.AtBit x C)
    (hy : m.v.b y = 1) (he : F.v.Q z y = F.v.Q x y) :
    F.total z y - F.total x y = l*(B-C) ∧
    F.total z (-y) - F.total x (-y) = -l*(B-C) := by
  have a := F.vd_eq he
  have b := F.v.d_opposite_eq a
  constructor
  · rw [F.bit_balance h.toParBase k,F.bit_balance h.toParBase k',a,hy]
    ring
  rw [F.bit_balance h.toParBase k,F.bit_balance h.toParBase k',b,map_neg,hy]
  ring

lemma total_pos_of_diff (h : m.ParInterior l t r) (k : F.AtBit z B) (k' : F.AtBit x C)
    (hy : m.v.b y = 1) (he : F.v.Q z y = F.v.Q x y) (hne : B ≠ C) :
    0 < F.total z y ∨ 0 < F.total z (-y) := by
  obtain ⟨a,b⟩ := F.total_diff h.toParRange k k' hy he
  have hn := mul_ne_zero h.ne (sub_ne_zero.mpr hne)
  by_contra! e
  apply hn
  rw [neg_mul] at b
  linarith only [a,b,e.1,e.2,F.par_nonneg h.toParBase k'.good y,
    F.par_nonneg h.toParBase k'.good (-y)]

lemma total_eq (h : m.ParBase l t r) (k : F.AtBit z B) (k' : F.AtBit x B)
    (he : F.v.Q z y = F.v.Q x y) :
    F.total z y = F.total x y ∧ F.total z (-y) = F.total x (-y) := by
  have a := F.vd_eq he
  have b := F.v.d_opposite_eq a
  constructor
  · rw [F.bit_balance h k,F.bit_balance h k',a]
  rw [F.bit_balance h k,F.bit_balance h k',b]

lemma move_N (h : m.ParBase l t r) (k : F.AtBit z m.e) (k' : F.AtBit x m.e)
    (hn : 0 < m.N z) (hn' : 0 < m.N x) (hm : peakJet z y = peakJet x y)
    (hq : F.v.Q z y = F.v.Q x y) (ht : F.t.d z y = F.t.d x y) :
    F.n.d z y = F.n.d x y := by
  rw [F.bit_minus h k,F.bit_minus h k',F.n.loss_zero hn,F.n.loss_zero hn',
    am,am,h.sign,F.vd_eq hq,ht] at hm
  linarith only [hm]

lemma move_T (h : m.ParBase l t r) (k : F.AtBit z m.e) (k' : F.AtBit x m.e)
    (ht : 0 < m.T z) (ht' : 0 < m.T x) (hm : peakJet z y = peakJet x y)
    (hq : F.v.Q z y = F.v.Q x y) (hn : F.n.d z y = F.n.d x y) :
    F.t.d z y = F.t.d x y := by
  rw [F.bit_plus h k,F.bit_plus h k',F.t.loss_zero ht,F.t.loss_zero ht',
    ap,ap,h.sign,F.vd_eq hq,hn] at hm
  linarith only [hm]

end MaxFive.Twin.Field
end
end

/- ParSliceBase -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin

structure FourBits (m : Twin) (p : X) : Prop where
  mem : p ∈ m.W
  zero : m.u.g p = 0
  neg_zero : m.u.g (-p) = 0
  bits : ∀ {B C : ℝ}, (B = 0 ∨ B = 1) → (C = 0 ∨ C = 1) →
    ∀ {U : Set X}, U ∈ 𝓝[↑m.W] p →
      ∃ z ∈ U, z ∈ m.W ∧ Bit (m.u.g z) B ∧ Bit (m.u.g (-z)) C

variable {m : Twin} {p : X} {l t r B D : ℝ}

theorem FourBits.good (e : m.FourBits p) (F : m.Field m.W) (h : m.ParRange l t r)
    (S : Finset (Form X)) (hB : B = 0 ∨ B = 1) (hD : D = 0 ∨ D = 1)
    {U : Set X} (hU : U ∈ 𝓝[↑m.W] p) :
    ∃ z ∈ U, F.AtBit z B ∧ F.AtBit (-z) D ∧ GeneralPoint m.W S z := by
  obtain ⟨x,hx,hw,b,c⟩ := e.bits hB hD (eventually_eventually_nhdsWithin.mpr hU)
  exact F.at_pair h S hw b c hx

structure ParSlice {m : Twin} (C : Chart m.oddData) where
  reg : C.α < 1
  r : ℝ
  cross : m.v.b C.D + r*m.v.b C.Z = 0

namespace ParSlice
variable {C : Chart m.oddData} (s : ParSlice C)

theorem mem_iff {x : X} : x ∈ m.W ↔ m.oddData.v x = 0 := by
  change m.v.b x = 0 ↔ m.v.signedB x = 0
  rw [PairGate.signedB_apply,mul_eq_zero]
  have sn : m.v.s ≠ 0 := by rcases m.v.sign with e|e <;> simp [e]
  exact (or_iff_right sn).symm

theorem signed_zero (x : X) : m.oddData.v x = 0 ↔ m.v.b x = 0 := mem_iff.symm

theorem signed_b (h : m.ParFace) (x : X) : m.oddData.u x = m.u.b x := by
  change m.u.signedB x = _
  rw [PairGate.signedB_apply,h.sign,one_mul]

theorem bv_x (C : Chart m.oddData) (c d a b z : ℝ) :
    m.v.b (C.x c d a b z) = d*m.v.b C.D + z*m.v.b C.Z := by
  have e := C.v_x c d a b z
  change m.v.signedB (C.x c d a b z) = d*m.v.signedB C.D + z*m.v.signedB C.Z at e
  simp only [PairGate.signedB_apply] at e
  rcases m.v.sign with f|f <;> rw [f] at e <;> linarith only [e]

theorem bu_x (C : Chart m.oddData) (h : m.ParFace) (c d a b z : ℝ) :
    m.u.b (C.x c d a b z) = d*m.u.b C.D + z*m.u.b C.Z := by
  simpa only [signed_b h] using C.u_x c d a b z

theorem cases (C : Chart m.oddData) :
    C.α = 1 ∨ m.v.b C.Z = 0 ∨ Nonempty (ParSlice C) := by
  rcases C.alpha_le_one.eq_or_lt with ha|ha
  · exact Or.inl ha
  by_cases hz : m.v.b C.Z = 0
  · exact Or.inr (Or.inl hz)
  exact Or.inr (Or.inr ⟨⟨ha, -m.v.b C.D / m.v.b C.Z,
    by rw [div_mul_cancel₀ _ hz,add_neg_cancel]⟩⟩)

def seam (C : Chart m.oddData) (a : ℝ) := C.x 0 0 1 a 0

theorem seam_V (C : Chart m.oddData) (a : ℝ) : seam C a ∈ m.oddData.V :=
  C.x_kernel 0 1 a

theorem seam_W (C : Chart m.oddData) (a : ℝ) : seam C a ∈ m.W :=
  mem_iff.mpr ((m.oddData.mem_V _).mp (seam_V C a)).2

theorem seam_b (C : Chart m.oddData) (a : ℝ) : m.u.b (seam C a) = 0 :=
  ((m.V_iff_b _).mp (seam_V C a)).1

theorem mem_x (c d a b : ℝ) : C.x c d a b (s.r*d) ∈ m.W := by
  rw [LinearMap.mem_ker,bv_x]
  linear_combination d*s.cross

include s in
theorem transverse : m.v.b C.Z ≠ 0 := by
  intro h
  have e := s.cross
  rw [h,mul_zero,add_zero] at e
  exact C.v_D_ne_zero ((signed_zero _).mpr h) ((signed_zero _).mpr e)

theorem mem_x_iff (c d a b z : ℝ) :
    C.x c d a b z ∈ m.W ↔ z = s.r*d := by
  refine ⟨fun h => ?_,fun e => e.symm ▸ s.mem_x c d a b⟩
  rw [LinearMap.mem_ker,bv_x] at h
  apply mul_right_cancel₀ s.transverse
  linear_combination h - d*s.cross

def axis := m.u.b C.D + s.r*m.u.b C.Z
def dir (d u v : ℝ) := C.x 0 d u v (s.r*d)

theorem dir_mem (d u v : ℝ) : s.dir d u v ∈ m.W := s.mem_x 0 d u v

theorem dir_b (h : m.ParFace) (d u v : ℝ) : m.u.b (s.dir d u v) = d*s.axis := by
  rw [dir,bu_x C h,axis]
  ring

theorem axis_ne (h : m.ParFace) : s.axis ≠ 0 := by
  intro e
  have z : s.dir 1 0 0 ∈ m.oddData.V := (m.V_iff_b _).mpr
    ⟨by rw [s.dir_b h,e,mul_zero],s.dir_mem 1 0 0⟩
  exact one_ne_zero ((C.x_mem _ _ _ _ _).mp z).1

theorem odd_V (h : m.ParFace) {x : X} (e : x ∈ m.oddData.V) :
    m.shAp.oddForm x = m.L x := by
  have w : x ∈ m.W := ((m.V_iff_b x).mp e).2
  have p : m.u.g x = m.u.g (-x) :=
    sub_eq_zero.mp ((h.b_on w).symm.trans ((m.V_iff_b x).mp e).1)
  have odd := m.oddData.odd_on_V x e
  rw [h.peak_on w,h.peak_on (m.W.neg_mem w),p,add_sub_add_right_eq_sub] at odd
  exact (m.shAp.oddForm_apply x).trans odd

theorem odd_dir (h : m.ParFace) (d u v : ℝ) :
    m.shAp.oddForm (s.dir d u v) =
      d*(m.shAp.oddForm C.D + s.r*m.shAp.oddForm C.Z) := by
  have z := odd_V h (C.x_kernel 0 u v)
  change m.shAp.oddForm (C.x 0 0 u v 0) = m.oddData.L (C.x 0 0 u v 0) at z
  rw [C.L_kernel,mul_zero] at z
  rw [dir,C.x_decomp,map_add,map_add,z,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  ring

end ParSlice
end MaxFive.Twin
end
end

/- VertBase -/
section
noncomputable section
namespace MaxFive.Twin

structure Vert (m : Twin) where
  C : Chart m.oddData
  face : m.ParFace
  zero : m.v.b C.Z = 0

namespace Vert
variable {m : Twin} (v : m.Vert)

def k := m.u.b v.C.Z
def H (a b : ℝ) := v.C.α*a + v.C.β*b
def d := 2 / m.v.b v.C.D
def y := v.C.x (v.d/2) (v.d/2) 0 0 (-v.d/2)
def pt (a b c : ℝ) := v.C.x 0 0 a b (c-v.C.α*a-v.C.β*b)

lemma b_x (c δ a b z : ℝ) :
    m.u.b (v.C.x c δ a b z) = δ*m.u.b v.C.D + z*v.k :=
  ParSlice.bu_x v.C v.face c δ a b z

lemma b_axis (c a b z : ℝ) : m.u.b (v.C.x c 0 a b z) = z*v.k := by
  rw [v.b_x,zero_mul,zero_add]

lemma bv_x (c δ a b z : ℝ) : m.v.b (v.C.x c δ a b z) = δ*m.v.b v.C.D := by
  rw [ParSlice.bv_x,v.zero,mul_zero,add_zero]

lemma mem_x (c a b z : ℝ) : v.C.x c 0 a b z ∈ m.W := by
  rw [LinearMap.mem_ker,v.bv_x,zero_mul]

lemma bv_ne : m.v.b v.C.D ≠ 0 := fun h =>
  v.C.v_D_ne_zero ((ParSlice.signed_zero _).mpr v.zero) ((ParSlice.signed_zero _).mpr h)

lemma k_ne : v.k ≠ 0 := by
  intro h
  have e := (m.V_iff_b _).mpr (show m.u.b v.C.Z = 0 ∧ m.v.b v.C.Z = 0 from ⟨h,v.zero⟩)
  exact one_ne_zero ((v.C.x_mem 0 0 0 0 1).mp e).2

lemma d_ne : v.d ≠ 0 := div_ne_zero (by norm_num) v.bv_ne

lemma mem_iff (c δ a b z : ℝ) : v.C.x c δ a b z ∈ m.W ↔ δ = 0 := by
  rw [LinearMap.mem_ker,v.bv_x,mul_eq_zero,or_iff_left v.bv_ne]

lemma y_b : m.v.b v.y = 1 := by
  rw [y,v.bv_x,d]
  have e := v.bv_ne
  field_simp

lemma y_raw : v.y = v.C.raw v.d v.d 0 0 0 := by
  apply v.C.ext <;> simp [y,Chart.x,Chart.raw]
  ring

lemma y0 : v.y (v.C.π 0) = v.d := by rw [v.y_raw]; simp [Chart.raw]
lemma y1 : v.y (v.C.π 1) = v.d := by rw [v.y_raw]; simp [Chart.raw]
lemma y2 : v.y (v.C.π 2) = 0 := by rw [v.y_raw]; simp [Chart.raw]
lemma y3 : v.y (v.C.π 3) = 0 := by rw [v.y_raw]; simp [Chart.raw]
lemma y4 : v.y (v.C.π 4) = 0 := by rw [v.y_raw]; simp [Chart.raw]

lemma pt_mem (a b c : ℝ) : v.pt a b c ∈ m.W := v.mem_x _ _ _ _

lemma pt_b (a b c : ℝ) : m.u.b (v.pt a b c) = (c-v.H a b)*v.k := by
  rw [pt,v.b_axis,H]
  ring

lemma pt_raw (a b c : ℝ) : v.pt a b c = v.C.raw a (-a) b (-b) c := by
  apply v.C.ext <;> simp [pt,Chart.x,Chart.raw]
  ring

lemma pt0 (a b c : ℝ) : v.pt a b c (v.C.π 0) = a := by rw [v.pt_raw];simp [Chart.raw]
lemma pt1 (a b c : ℝ) : v.pt a b c (v.C.π 1) = -a := by rw [v.pt_raw];simp [Chart.raw]
lemma pt2 (a b c : ℝ) : v.pt a b c (v.C.π 2) = b := by rw [v.pt_raw];simp [Chart.raw]
lemma pt3 (a b c : ℝ) : v.pt a b c (v.C.π 3) = -b := by rw [v.pt_raw];simp [Chart.raw]
lemma pt4 (a b c : ℝ) : v.pt a b c (v.C.π 4) = c := by rw [v.pt_raw];simp [Chart.raw]

lemma pt_neg (a b c : ℝ) : -v.pt a b c = v.pt (-a) (-b) (-c) := by
  apply v.C.ext <;> simp [pt,Chart.x,Chart.raw]
  ring

lemma pt_add (a b c r s t : ℝ) :
    v.pt a b c + v.pt r s t = v.pt (a+r) (b+s) (c+t) := by
  apply v.C.ext <;> simp [pt,Chart.x,Chart.raw] <;> ring

lemma pt_smul (r a b c : ℝ) : r • v.pt a b c = v.pt (r*a) (r*b) (r*c) := by
  apply v.C.ext <;> simp [pt,Chart.x,Chart.raw]
  ring

lemma pt_zero : v.pt 0 0 0 = 0 := by simpa [pt] using v.C.x_zero

lemma pt_pos : v.pt 0 0 1 = v.C.Z := by simp [pt,Chart.Z]

lemma pt_minus : v.pt 0 0 (-1) = -v.C.Z := by
  simpa only [v.pt_pos,neg_zero] using (v.pt_neg 0 0 1).symm

lemma peak_pt (a b c : ℝ) : peak5 (v.pt a b c) = max (max |a| |b|) c := by
  rw [v.pt_raw,v.C.peak_raw,abs_eq_max_neg,abs_eq_max_neg]

lemma peak_rev (a b c : ℝ) : peak5 (-v.pt a b c) = max (max |a| |b|) (-c) := by
  rw [v.pt_neg,v.peak_pt,abs_neg,abs_neg]

end Vert
end MaxFive.Twin
end
end

/- ParInteriorVertBase -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.Vert

variable {m : Twin} (v : m.Vert)

def low (a b : ℝ) := v.pt a b (-1)
def tan (a b : ℝ) := v.pt a b 0

lemma low_mem (a b : ℝ) : v.low a b ∈ m.W := v.pt_mem _ _ _
lemma tan_mem (a b : ℝ) : v.tan a b ∈ m.W := v.pt_mem _ _ _
lemma low_zero : v.low 0 0 = -v.C.Z := v.pt_minus
lemma tan_zero : v.tan 0 0 = 0 := v.pt_zero

lemma tan_neg (a b : ℝ) : -v.tan a b = v.tan (-a) (-b) := by
  rw [tan,v.pt_neg,neg_zero]
  rfl

lemma tan_add (a b c d : ℝ) : v.tan a b + v.tan c d = v.tan (a+c) (b+d) := by
  rw [tan,tan,v.pt_add,add_zero]
  rfl

lemma tan_smul (r a b : ℝ) : r • v.tan a b = v.tan (r*a) (r*b) := by
  rw [tan,v.pt_smul,mul_zero]
  rfl

lemma tan_lin (a b : ℝ) : v.tan a b = a • v.tan 1 0 + b • v.tan 0 1 := by
  rw [v.tan_smul,v.tan_smul,v.tan_add,mul_one,mul_one,mul_zero,mul_zero,add_zero,zero_add]

lemma low_lin (a b : ℝ) : v.low a b = v.low 0 0 + v.tan a b := by
  rw [low,low,tan,v.pt_add,zero_add,zero_add,add_zero]

lemma low_lin_neg (a b : ℝ) : v.low (-a) (-b) = v.low 0 0 - v.tan a b := by
  rw [v.low_lin,sub_eq_add_neg,v.tan_neg]

lemma tan_cont : Continuous (fun z : ℝ × ℝ => v.tan z.1 z.2) := by
  have he : (fun z : ℝ × ℝ => v.tan z.1 z.2) =
      (fun z => z.1 • v.tan 1 0 + z.2 • v.tan 0 1) := funext fun z => v.tan_lin z.1 z.2
  rw [he]
  exact (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)

lemma low_cont : Continuous (fun z : ℝ × ℝ => v.low z.1 z.2) := by
  have he : (fun z : ℝ × ℝ => v.low z.1 z.2) =
      (fun z => v.low 0 0 + v.tan z.1 z.2) := funext fun z => v.low_lin z.1 z.2
  rw [he]
  exact continuous_const.add v.tan_cont

lemma even_pair {g : X → ℝ} (hg : Shallow g) (a b : ℝ) :
    g (v.low a b) + g (v.low (-a) (-b)) - 2*g (v.low 0 0) =
      g (-(v.low a b)) + g (-(v.low (-a) (-b))) - 2*g (-(v.low 0 0)) := by
  obtain ⟨L,hL⟩ := hg.odd
  have e := hL (v.low a b)
  have f := hL (v.low (-a) (-b))
  have h : L (v.low a b) + L (v.low (-a) (-b)) = 2*L (v.low 0 0) := by
    rw [v.low_lin_neg,v.low_lin a b,map_sub,map_add]
    ring
  linarith only [e,f,h,hL (v.low 0 0)]

structure Germ {g : X → ℝ} (p : Profile m.W g) (δ : ℝ) where
  L : Form X
  c : ℝ
  center : ∀ {a b : ℝ}, max |a| |b| < δ → g (v.low a b) = 0 → g (v.low 0 0) = 0
  diff : ∀ {a b : ℝ}, max |a| |b| < δ →
    g (v.low a b) - g (v.low (-a) (-b)) = L (v.tan a b)
  sum : ∀ {a b : ℝ}, max |a| |b| < δ → GeneralPoint m.W p.S (v.low a b) →
    GeneralPoint m.W p.S (v.low (-a) (-b)) →
    p.d (v.low a b) v.y + p.d (v.low (-a) (-b)) v.y = c
  rev_center : ∀ {a b : ℝ}, max |a| |b| < δ → g (-(v.low a b)) = 0 → g (-(v.low 0 0)) = 0

structure Frame where
  F : m.Field m.W
  δ : ℝ
  pos : 0 < δ
  bound : δ ≤ 1
  n : v.Germ F.n δ
  t : v.Germ F.t δ
  u : v.Germ F.u δ
  w : v.Germ F.v δ
  generic : ∀ (a b : ℝ) {U : Set (ℝ × ℝ)}, U ∈ 𝓝 (a,b) →
    ∃ i j : ℝ, (i,j) ∈ U ∧ F.Good (v.pt i j (-1)) ∧ F.Good (v.pt (-i) (-j) (-1))

namespace Frame
variable {v} (f : v.Frame) {a b : ℝ}

def Small (a b : ℝ) := max |a| |b| < f.δ
def Regular (a b : ℝ) := f.Small a b ∧ f.F.Good (v.low a b) ∧ f.F.Good (v.low (-a) (-b))

def ln := f.n.L
def lt := f.t.L
def cn := f.n.c
def ct := f.t.c
def cu := f.u.c
def cv := f.w.c

lemma n_center (h : f.Small a b) (hz : m.N (v.low a b) = 0) : m.N (v.low 0 0) = 0 :=
  f.n.center h hz

lemma t_center (h : f.Small a b) (hz : m.T (v.low a b) = 0) : m.T (v.low 0 0) = 0 :=
  f.t.center h hz

lemma n_rev_center (h : f.Small a b) (hz : m.N (-(v.low a b)) = 0) :
    m.N (-(v.low 0 0)) = 0 := f.n.rev_center h hz

lemma t_rev_center (h : f.Small a b) (hz : m.T (-(v.low a b)) = 0) :
    m.T (-(v.low 0 0)) = 0 := f.t.rev_center h hz

lemma n_diff (h : f.Small a b) :
    m.N (v.low a b) - m.N (v.low (-a) (-b)) = f.ln (v.tan a b) := f.n.diff h

lemma t_diff (h : f.Small a b) :
    m.T (v.low a b) - m.T (v.low (-a) (-b)) = f.lt (v.tan a b) := f.t.diff h

lemma n_sum (h : f.Regular a b) :
    f.F.n.d (v.low a b) v.y + f.F.n.d (v.low (-a) (-b)) v.y = f.cn :=
  f.n.sum h.1 h.2.1.n h.2.2.n

lemma t_sum (h : f.Regular a b) :
    f.F.t.d (v.low a b) v.y + f.F.t.d (v.low (-a) (-b)) v.y = f.ct :=
  f.t.sum h.1 h.2.1.t h.2.2.t

lemma u_sum (h : f.Regular a b) :
    f.F.u.d (v.low a b) v.y + f.F.u.d (v.low (-a) (-b)) v.y = f.cu :=
  f.u.sum h.1 h.2.1.u h.2.2.u

lemma v_sum (h : f.Regular a b) :
    f.F.v.d (v.low a b) v.y + f.F.v.d (v.low (-a) (-b)) v.y = f.cv :=
  f.w.sum h.1 h.2.1.v h.2.2.v

lemma small_zero : f.Small 0 0 := by simpa [Small] using f.pos

lemma small_near (h : f.Small a b) : ∀ᶠ z : ℝ × ℝ in 𝓝 (a,b), f.Small z.1 z.2 :=
  (continuous_fst.abs.max continuous_snd.abs).continuousAt.eventually_lt_const h

lemma dense (h : f.Small a b) {U : Set (ℝ × ℝ)} (hu : U ∈ 𝓝 (a,b)) :
    ∃ i j : ℝ, (i,j) ∈ U ∧ f.Regular i j := by
  obtain ⟨i,j,⟨e,k⟩,s,t⟩ := f.generic a b (inter_mem hu (f.small_near h))
  exact ⟨i,j,e,k,s,t⟩

lemma small_neg (h : f.Small a b) : f.Small (-a) (-b) := by
  simpa only [Small,abs_neg] using h

lemma regular_neg (h : f.Regular a b) : f.Regular (-a) (-b) := by
  refine ⟨f.small_neg h.1,h.2.2,?_⟩
  rw [neg_neg,neg_neg]
  exact h.2.1

lemma small_lt (h : f.Small a b) : max |a| |b| < 1 := lt_of_lt_of_le h f.bound

lemma reg_lt (h : f.Regular a b) : max |a| |b| < 1 := f.small_lt h.1

end Frame
end MaxFive.Twin.Vert
end
end

/- ParInteriorVertLocal -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.Vert

variable {m : Twin} {v : m.Vert} {g : X → ℝ} {p : Profile m.W g}

def Germ.shrink {δ ε : ℝ} (j : v.Germ p δ) (e : ε ≤ δ) : v.Germ p ε where
  L := j.L
  c := j.c
  center a := j.center (lt_of_lt_of_le a e)
  sum a := j.sum (lt_of_lt_of_le a e)
  diff a := j.diff (lt_of_lt_of_le a e)
  rev_center a := j.rev_center (lt_of_lt_of_le a e)

private lemma near_center {f : ℝ × ℝ → ℝ} (h : Continuous f) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (0,0), f z = 0 → f (0,0) = 0 := by
  by_cases e : f (0,0) = 0
  · exact Eventually.of_forall fun _ _ => e
  filter_upwards [h.continuousAt.eventually_ne e] with z k
  exact fun q => (k q).elim

private lemma near_odd (hg : Shallow g) (x : X) :
    ∃ L : Form X, ∀ᶠ z in 𝓝 (0 : X), ∀ᶠ w in 𝓝 z, g (x+w) - g (x-w) = L w := by
  obtain ⟨D,hD,s⟩ := hg.jet x
  obtain ⟨L,hL⟩ := s.odd
  refine ⟨L,eventually_eventually_nhds.mpr ?_⟩
  have c : Tendsto (fun w : X => -w) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.continuousAt (x := (0:X))).tendsto
  have e := hg.jet_local_zero hD
  filter_upwards [e,c.eventually e] with w a b
  rw [sub_eq_add_neg x w,a,b,← hL w]
  ring

private lemma sum_of_near (p : Profile m.W g) (x z y : X) (L : Form X)
    (e : ∀ᶠ w in 𝓝 z, g (x+w) - g (x-w) = L w)
    (a : GeneralPoint m.W p.S (x+z)) (b : GeneralPoint m.W p.S (x-z)) :
    p.d (x+z) y + p.d (x-z) y = L y + 2*p.K y := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hr : Tendsto (fun t : ℝ => z + t • y) (𝓝[>] 0) (𝓝 z) := by
    simpa using (tendsto_const_nhds (x := z)).add (ht.smul (tendsto_const_nhds (x := y)))
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  obtain ⟨t,h,i,j,q⟩ := (hp.and ((p.jet a y).and ((p.jet b (-y)).and
    (hr.eventually e)))).exists
  rw [← add_assoc,show x - (z + t • y) = x-z + t • (-y) by rw [smul_neg];abel,
    i,j,map_add,map_smul,smul_eq_mul] at q
  have w : p.d (x+z) y - p.d (x-z) (-y) = L y := by
    apply mul_left_cancel₀ h.ne'
    linarith only [e.self_of_nhds,q]
  linarith only [w,p.d_sum (x-z) y]

lemma exists_germ (v : m.Vert) (p : Profile m.W g) (hg : Shallow g) :
    ∃ δ : ℝ, 0 < δ ∧ Nonempty (v.Germ p δ) := by
  obtain ⟨L,hL⟩ := near_odd hg (v.low 0 0)
  have c : Tendsto (fun z : ℝ × ℝ => v.tan z.1 z.2) (𝓝 (0,0)) (𝓝 0) := by
    simpa only [v.tan_zero] using (v.tan_cont.continuousAt (x := (0,0))).tendsto
  have e := (c.eventually hL).and ((near_center (hg.cont.comp v.low_cont)).and
    (near_center (hg.cont.comp v.low_cont.neg)))
  obtain ⟨δ,hδ,w⟩ := Metric.mem_nhds_iff.mp e
  have b {a b : ℝ} (h : max |a| |b| < δ) : (a,b) ∈ Metric.ball ((0,0) : ℝ × ℝ) δ := by
    simpa only [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,sub_zero] using h
  refine ⟨δ,hδ,⟨⟨L,L v.y + 2*p.K v.y,?_,?_,?_,?_⟩⟩⟩
  · intro a b' h
    exact (w (b h)).2.1
  · intro a b' h
    rw [v.low_lin_neg,v.low_lin a b']
    exact (w (b h)).1.self_of_nhds
  · intro a b' h
    rw [v.low_lin_neg,v.low_lin a b']
    exact sum_of_near p _ _ _ L (w (b h)).1
  intro a b' h
  exact (w (b h)).2.2

lemma frame_of_dense (v : m.Vert) (F : m.Field m.W)
    (h : ∀ (a b : ℝ) {U : Set (ℝ × ℝ)}, U ∈ 𝓝 (a,b) →
      ∃ i j : ℝ, (i,j) ∈ U ∧ F.Good (v.pt i j (-1)) ∧ F.Good (v.pt (-i) (-j) (-1))) :
    Nonempty v.Frame := by
  obtain ⟨a,ha,⟨n⟩⟩ := v.exists_germ F.n m.shN
  obtain ⟨b,hb,⟨t⟩⟩ := v.exists_germ F.t m.shT
  obtain ⟨c,hc,⟨u⟩⟩ := v.exists_germ F.u m.u.sh
  obtain ⟨d,hd,⟨w⟩⟩ := v.exists_germ F.v m.v.sh
  let δ := min 1 (min (min a b) (min c d))
  have he : δ ≤ min (min a b) (min c d) := min_le_right _ _
  have hp : 0 < δ := lt_min one_pos (lt_min (lt_min ha hb) (lt_min hc hd))
  have e := le_min_iff.mp he
  have q := le_min_iff.mp e.1
  have r := le_min_iff.mp e.2
  exact ⟨⟨F,δ,hp,min_le_left _ _,n.shrink q.1,t.shrink q.2,u.shrink r.1,w.shrink r.2,h⟩⟩

end MaxFive.Twin.Vert
end
end

/- VertFold -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.Vert

variable {m : Twin} (v : m.Vert)

private lemma step (a b c t : ℝ) :
    v.pt a b c + t • v.pt 1 0 0 = v.pt (a+t) b c := by
  rw [v.pt_smul,v.pt_add,mul_one,mul_zero,add_zero,add_zero]

/-- A tie at the two negative coordinates cannot terminate where the fifth wins. -/
theorem fold {S : X → ℝ} (hS : Shallow S)
    (he : ∀ a b c, a ≤ 0 → b ≤ 0 → 0 < c → S (v.pt a b c) = max (max |a| |b|) c) :
    False := by
  have small (r : ℝ) (hr : 0 < r) : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < r :=
    (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from eventually_mem_nhdsWithin).and
      ((eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds)
  have h := Four.kink_exchange hS (v.pt (-1) (-1) 0) (v.pt 0 0 1) (v.pt 1 0 0)
  obtain ⟨c,⟨hc,hc'⟩,hh⟩ := ((small (1/2) (by norm_num)).and h).exists
  obtain ⟨t,⟨ht,ht'⟩,hk⟩ := ((small c hc).and hh).exists
  have left (r : ℝ) (hr : r ≤ 1) :
      S (v.pt (-1+r) (-1) c) = max (1-r) 1 := by
    rw [he _ _ _ (by linarith) (by norm_num) hc,
      abs_of_nonpos (show -1+r ≤ 0 by linarith),abs_neg,abs_one,
      max_eq_left (le_trans (show c ≤ 1 by linarith) (le_max_right _ _))]
    rw [show -(-1+r) = 1-r by ring]
  have right (r : ℝ) (hr : -c < r) (hr' : r < c) :
      S (v.pt (-c+r) (-c) 1) = 1 := by
    rw [he _ _ _ (by linarith) (by linarith) zero_lt_one,
      abs_of_nonpos (show -c+r ≤ 0 by linarith),abs_neg,abs_of_pos hc]
    exact max_eq_right (max_le (by linarith) (by linarith))
  have l0 : S (v.pt (-1) (-1) c) = 1 := by simpa using left 0 zero_le_one
  have r0 : S (v.pt (-c) (-c) 1) = 1 := by simpa using right 0 (by linarith) hc
  simp only [v.pt_smul,mul_zero,mul_one,mul_neg,zero_add,add_zero,v.pt_add] at hk
  unfold Four.kink at hk
  rw [v.step,v.step,v.step,v.step,l0,r0,left t (by linarith),left (-t) (by linarith),
    right t (by linarith) ht',right (-t) (by linarith) (by linarith),
    max_eq_right (show 1-t ≤ 1 by linarith),max_eq_left (show 1 ≤ 1- -t by linarith)] at hk
  linarith only [hk,ht]

def slope := m.shAp.oddForm v.C.Z

lemma odd_ap (a b c : ℝ) :
    m.Ap (v.pt a b c) - m.Ap (-v.pt a b c) = (c-v.H a b)*v.slope := by
  have z := ParSlice.odd_V v.face (v.C.x_kernel 0 a b)
  change m.shAp.oddForm (v.C.x 0 0 a b 0) = m.oddData.L (v.C.x 0 0 a b 0) at z
  rw [v.C.L_kernel,mul_zero] at z
  rw [← m.shAp.oddForm_apply,pt,v.C.x_decomp,map_add,map_add,z,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul,H,slope]
  ring

lemma odd_g (a b c : ℝ) :
    m.u.g (v.pt a b c) - m.u.g (-v.pt a b c) = (c-v.H a b)*v.k := by
  rw [← v.face.b_on (v.pt_mem _ _ _),v.pt_b]

lemma odd_peak (a b c : ℝ) :
    max (max |a| |b|) c - max (max |a| |b|) (-c) =
      (c-v.H a b)*v.slope + (rel (m.u.g (v.pt a b c)) - rel (m.u.g (-v.pt a b c))) := by
  rw [← v.peak_pt,← v.peak_rev,v.face.peak_on (v.pt_mem _ _ _),
    v.face.peak_on (m.W.neg_mem (v.pt_mem _ _ _)),← v.odd_ap]
  ring

lemma slope_zero (hp : 0 < v.k) : v.slope = 0 := by
  have hx : 0 < 1-v.H (-1) (-1) := by
    rw [H]
    linarith only [v.C.alpha_nonneg,v.C.beta_nonneg]
  refine le_antisymm ?_ ?_
  · have h₁ := v.odd_peak (-1) (-1) 1
    norm_num at h₁
    have h₂ := v.odd_g (-1) (-1) 1
    have h₃ := sub_nonneg.mp (h₂.symm ▸ (mul_pos hx hp).le :
        0 ≤ m.u.g (v.pt (-1) (-1) 1) - m.u.g (-v.pt (-1) (-1) 1))
    have h₄ := max_le_max_left 0 h₃
    by_contra! h
    have h₅ := mul_pos hx h
    unfold rel at h₁
    linarith only [h₁,h₄,h₅]
  · by_contra! h
    apply v.fold (m.shAp.add m.u.sh)
    intro a b c ha hb hc
    have he := v.odd_peak a b c
    have hh : 0 < c-v.H a b :=
      sub_pos.mpr (lt_of_le_of_lt (add_nonpos (mul_nonpos_of_nonneg_of_nonpos v.C.alpha_nonneg ha)
        (mul_nonpos_of_nonneg_of_nonpos v.C.beta_nonneg hb)) hc)
    have h₁ := mul_neg_of_pos_of_neg hh h
    have h₂ := max_le_max_left (max |a| |b|) (show -c ≤ c by linarith)
    have h₃ : 0 < rel (m.u.g (v.pt a b c)) := by
      linarith only [he,h₁,h₂,rel_nonneg (m.u.g (-v.pt a b c))]
    have hg : 0 ≤ m.u.g (v.pt a b c) := by
      by_contra! hn
      rw [rel_of_nonpos hn.le] at h₃
      exact (lt_irrefl _ h₃)
    rw [← v.peak_pt,v.face.peak_on (v.pt_mem _ _ _),rel_of_nonneg hg]

end MaxFive.Twin.Vert
end
end

/- VertFlip -/
section
noncomputable section
namespace MaxFive.Twin.Vert

variable {m : Twin} (v : m.Vert)

def rechart {n : Twin} (h : n.oddData.V = m.oddData.V) : Chart n.oddData where
  π := v.C.π
  α := v.C.α
  β := v.C.β
  beta_nonneg := v.C.beta_nonneg
  beta_le_alpha := v.C.beta_le_alpha
  sum_le := v.C.sum_le
  mem x := by rw [h]; exact v.C.mem x

def flip : m.flip.Vert where
  C := v.rechart m.flip_V
  face := v.face.flip
  zero := v.zero

lemma flip_k : v.flip.k = -v.k := by
  change m.u.flip.b v.C.Z = -m.u.b v.C.Z
  rw [m.u.flip_b,LinearMap.neg_apply]

lemma flip_d : v.flip.d = v.d := rfl
lemma flip_alpha : v.flip.C.α = v.C.α := rfl
lemma flip_beta : v.flip.C.β = v.C.β := rfl
lemma flip_x (r δ a b z : ℝ) : v.flip.C.x r δ a b z = v.C.x r δ a b z := by
  unfold Chart.x Chart.raw
  rw [v.flip_alpha,v.flip_beta]
  rfl
lemma flip_y : v.flip.y = v.y := by rw [y,y,v.flip_d,v.flip_x]
lemma flip_pt (a b c : ℝ) : v.flip.pt a b c = v.pt a b c := by
  rw [pt,pt,v.flip_alpha,v.flip_beta,v.flip_x]
lemma flip_H (a b : ℝ) : v.flip.H a b = v.H a b := rfl
lemma flip_Z : v.flip.C.Z = v.C.Z := v.flip_x _ _ _ _ _

variable (hz : ∀ x, m.v.b x = 0 → m.v.g x = 0)

def flipV (hz : ∀ x, m.v.b x = 0 → m.v.g x = 0) : m.flipV.Vert where
  C := v.rechart m.flipV_V
  face := by
    refine ⟨v.face.sign,?_,?_⟩
    · intro x hx
      rw [m.flipV_W] at hx
      rw [m.flipV_Ap,hz x hx,mul_zero,add_zero]
      exact v.face.peak_on hx
    · intro x hx
      rw [m.flipV_W] at hx
      exact v.face.b_on hx
  zero := by
    change m.v.flip.b v.C.Z = 0
    rw [m.v.flip_b,LinearMap.neg_apply,v.zero,neg_zero]

lemma flipV_k : (v.flipV hz).k = v.k := rfl

lemma flipV_d : (v.flipV hz).d = -v.d := by
  change 2 / m.v.flip.b v.C.D = -(2 / m.v.b v.C.D)
  rw [m.v.flip_b,LinearMap.neg_apply,div_neg]

lemma flipV_alpha : (v.flipV hz).C.α = v.C.α := rfl
lemma flipV_beta : (v.flipV hz).C.β = v.C.β := rfl
lemma flipV_x (r δ a b z : ℝ) : (v.flipV hz).C.x r δ a b z = v.C.x r δ a b z := by
  unfold Chart.x Chart.raw
  rw [v.flipV_alpha,v.flipV_beta]
  rfl
lemma flipV_y : (v.flipV hz).y = -v.y := by
  rw [y,y,v.flipV_d,v.flipV_x,v.C.x_neg]
  simp [neg_div]
lemma flipV_pt (a b c : ℝ) : (v.flipV hz).pt a b c = v.pt a b c := by
  rw [pt,pt,v.flipV_alpha,v.flipV_beta,v.flipV_x]
lemma flipV_H (a b : ℝ) : (v.flipV hz).H a b = v.H a b := rfl
lemma flipV_Z : (v.flipV hz).C.Z = v.C.Z := v.flipV_x hz _ _ _ _ _

end MaxFive.Twin.Vert
end
end

