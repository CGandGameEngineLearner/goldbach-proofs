import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup005

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.IntMesh
section
open Finset
open scoped Classical
namespace ChenMoving.Box

theorem div_gap_last {a b c d L : ℤ} (hb : 0<b) (hd : 0<d)
    (h : a*d-c*b≤L*(b*d)) : a/b-c/d ≤ L := by
  rw [sub_le_comm,Int.le_ediv_iff_mul_le hd]
  have he := mul_le_mul_of_nonneg_right ((Int.le_ediv_iff_mul_le hb).mp (le_refl (a/b))) hd.le
  apply le_of_mul_le_mul_right _ hb
  linarith only [he,h]

theorem div_gap {a b c d L : ℤ} (hb : 0<b) (hd : 0<d)
    (h : |a*d-c*b|≤L*(b*d)) : |a/b-c/d| ≤ L := by
  refine abs_sub_le_iff.mpr ⟨div_gap_last hb hd (abs_le.mp h).2,div_gap_last hd hb ?_⟩
  linarith only [(abs_le.mp h).1,(abs_le.mp h).2]

theorem div_same {a b c L : ℤ} (hb : 0<b)
    (h : |a-c|≤L*b) : |a/b-c/b| ≤ L := by
  apply div_gap hb hb
  rw [←sub_mul,abs_mul,abs_of_pos hb,←mul_assoc]
  exact mul_le_mul_of_nonneg_right h hb.le

theorem same_gap_last {a b c d : ℤ} (hb : 0<b) (hd : 0<d)
    (h : a/b=c/d) : a*d-c*b≤b*d := by
  have h₁ := mul_le_mul_of_nonneg_right (Int.lt_ediv_add_one_mul_self a hb).le hd.le
  rw [h] at h₁
  have h₂ := mul_le_mul_of_nonneg_right ((Int.le_ediv_iff_mul_le hd).mp (le_refl (c/d))) hb.le
  linarith only [h₁,h₂]

theorem same_gap {a b c d : ℤ} (hb : 0<b) (hd : 0<d)
    (h : a/b=c/d) : |a*d-c*b|≤b*d := by
  rw [abs_sub_le_iff,mul_comm b d]
  exact ⟨by rw [mul_comm d b]; exact same_gap_last hb hd h,same_gap_last hd hb h.symm⟩

theorem same_div {a b c : ℤ} (hb : 0<b) (h : a/b=c/b) : |a-c|≤b := by
  have he := same_gap hb hb h
  rw [←sub_mul,abs_mul,abs_of_pos hb] at he
  exact le_of_mul_le_mul_right he hb

theorem same_square {a c K R S t : ℤ} (hr : 0<R) (hs : 0<S) (hk : 0<K)
    (ha : R≤a) (hc : R≤c) (ht : S≤t)
    (h : a^2*t/(K*R*S)=c^2*t/(K*R*S)) : |a-c|≤K := by
  have hb := same_div (by positivity : 0<K*R*S) h
  rw [←sub_mul,sq_sub_sq,abs_mul,abs_mul,abs_of_pos (by omega : 0<a+c),
    abs_of_pos (hs.trans_le ht)] at hb
  have he := mul_le_mul (mul_le_mul_of_nonneg_right
    (show R≤a+c by omega) (abs_nonneg (a-c))) ht hs.le (mul_nonneg (by omega) (abs_nonneg _))
  apply le_of_mul_le_mul_right _ (mul_pos hr hs)
  linarith only [hb,he]

end ChenMoving.Box
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.GridBox
section
open Finset
open scoped Classical
namespace ChenMoving.Box

structure Grid where
  A : ℤ
  R : ℤ
  S : ℤ
  K : ℤ
  V : ℤ
  pa : 1≤A
  pr : 0<R
  ps : 0<S
  pk : 0<K
  kv : K≤V
  vr : V≤R

theorem Grid.pv (G : Grid) : 0<G.V := G.pk.trans_le G.kv
theorem Grid.pt (G : Grid) : 0<G.A := by have := G.pa;omega

namespace Ticket
def cell (G : Grid) (e : Ticket) : ℤ × ℤ × ℤ :=
  (e.n^2*e.t/(G.K*G.R*G.S), e.v^2*e.t/(G.K*G.R*G.S), e.w*(G.R*G.S)/(e.a*G.V))

structure Fits (G : Grid) (k : ℤ) (e : Ticket) : Prop extends Good k e where
  nr : G.R≤e.n
  vr : G.R≤e.v
  ts : G.S≤e.t
  na : e.n≤G.A*G.R
  va : e.v≤G.A*G.R
  ta : e.t≤G.A*G.S

theorem Fits.lo {G : Grid} {k : ℤ} {e : Ticket} (h : Fits G k e) :
    G.R*G.S≤e.a := mul_le_mul h.nr h.ts G.ps.le h.n.le

theorem equal_inputs {G : Grid} {k : ℤ} {e f : Ticket}
    (he : Fits G k e) (hf : Fits G k f)
    (ht : e.t=f.t) (h : cell G e=cell G f) :
    |e.n-f.n|≤G.K ∧ |e.v-f.v|≤G.K ∧
    |e.n*f.w-f.n*e.w| ≤ G.A^3*G.R*G.V := by
  simp only [cell,Prod.mk.injEq,ht] at h
  refine ⟨same_square G.pr G.ps G.pk he.nr hf.nr hf.ts h.1,
    same_square G.pr G.ps G.pk he.vr hf.vr hf.ts h.2.1,?_⟩
  have hr := G.pr
  have hs := G.ps
  have hv := G.pv
  have ht' := hf.t
  have ha := G.pt
  have hh := same_gap (mul_pos he.toGood.pa hv) (mul_pos hf.toGood.pa hv) h.2.2
  unfold a at hh
  rw [ht,show e.w*(G.R*G.S)*(f.n*f.t*G.V)-f.w*(G.R*G.S)*(e.n*f.t*G.V) =
      -(e.n*f.w-f.n*e.w)*(G.R*G.S*G.V*f.t) by ring,
    abs_mul,abs_neg,abs_of_pos (by positivity : 0<G.R*G.S*G.V*f.t)] at hh
  have hmul : e.n*f.n*f.t ≤ (G.A*G.R)*(G.A*G.R)*(G.A*G.S) := by
    have := he.n;have := hf.n
    gcongr
    · exact he.na
    · exact hf.na
    · exact hf.ta
  apply le_of_mul_le_mul_right _ (by positivity : 0<G.R*G.S*G.V*f.t)
  apply hh.trans
  linarith only [mul_le_mul_of_nonneg_right hmul (by positivity : 0≤G.V^2*f.t)]

theorem cell_distance {G : Grid} {k B : ℤ} {e f : Ticket}
    (he : Fits G k e) (hf : Fits G k f) (hb : 0≤B)
    (hn : |e.n^2*e.t-f.n^2*f.t|≤B*(G.K*G.R*G.S))
    (hv : |e.v^2*e.t-f.v^2*f.t|≤B*(G.K*G.R*G.S))
    (hw : |e.sep f|≤B*(G.R*G.S*G.V)) :
    let d := cell G e - cell G f
    |d.1|≤B ∧ |d.2.1|≤B ∧ |d.2.2|≤B := by
  have hr := G.pr
  have hs := G.ps
  have hp := G.pv
  have hk := G.pk
  refine ⟨div_same (by positivity) hn,div_same (by positivity) hv,
    div_gap (mul_pos he.toGood.pa hp) (mul_pos hf.toGood.pa hp) ?_⟩
  rw [show e.w*(G.R*G.S)*(f.a*G.V)-f.w*(G.R*G.S)*(e.a*G.V) =
      -e.sep f * (G.R*G.S*G.V) by unfold sep;ring,
    abs_mul,abs_neg,abs_of_pos (by positivity : 0<G.R*G.S*G.V)]
  apply (mul_le_mul_of_nonneg_right hw (by positivity)).trans
  have ha := he.lo
  have hb' := hf.lo
  have h₁ := mul_le_mul_of_nonneg_right ha hp.le
  have h₂ := mul_le_mul_of_nonneg_right hb' hp.le
  rw [mul_assoc B]
  exact mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (by positivity)
    (mul_nonneg he.toGood.pa.le hp.le)) hb
end Ticket

end ChenMoving.Box
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.Normalize
section
open Finset
open scoped Classical
namespace ChenMoving.Box

namespace Ticket

def normIndex (e : Ticket) := e.w/e.n-2
def lower (e : Ticket) (j : ℤ) := e.w-j*e.n
def mat (k : ℤ) (e : Ticket) (j : ℤ) : Mat :=
  ⟨e.n,e.v,e.lower j,(k+e.v*e.lower j)/e.n⟩
def matrices (k : ℤ) (p : Ticket × Ticket) :=
  (p.1.mat k p.1.normIndex,p.2.mat k p.1.normIndex)

theorem valid_mat {e : Ticket} {k : ℤ} (h : Good k e) (j : ℤ) :
    (e.mat k j).det=k := by
  have hh : e.n ∣ k+e.v*e.w := dvd_trans (dvd_mul_right _ _) h.main
  obtain ⟨x,hx⟩ := hh
  have he : e.n ∣ k+e.v*e.lower j := by
    refine ⟨x-e.v*j,?_⟩
    unfold lower
    linear_combination hx
  simp only [mat,Mat.det]
  rw [Int.mul_ediv_cancel' he]
  ring

theorem lower_bounds {e : Ticket} {k : ℤ} (h : Good k e) :
    2*e.n≤e.lower e.normIndex ∧ e.lower e.normIndex≤3*e.n := by
  have he := Int.emod_add_mul_ediv e.w e.n
  have hl := Int.emod_nonneg e.w h.n.ne'
  have hu := Int.emod_lt_of_pos e.w h.n
  unfold lower normIndex
  constructor <;> linarith only [he,hl,hu]

theorem mat_bounds {e : Ticket} {k : ℤ} {G : Grid} (h : Fits G k e)
    (hk : |k|≤G.R) :
    G.R≤(e.mat k e.normIndex).d ∧ (e.mat k e.normIndex).d≤4*G.A*G.R := by
  have hd := valid_mat h.toGood e.normIndex
  change e.n*(e.mat k e.normIndex).d-e.v*(e.lower e.normIndex)=k at hd
  obtain ⟨h₁,h₂⟩ := lower_bounds h.toGood
  have hl := mul_le_mul_of_nonneg_left h₁ h.v.le
  have hu := mul_le_mul_of_nonneg_left h₂ h.v.le
  have hb := mul_le_mul_of_nonneg_right h.vr h.n.le
  have hB := mul_le_mul_of_nonneg_right h.va h.n.le
  have hr := G.pr
  have h₃ : G.R≤G.R*e.n := le_mul_of_one_le_right hr.le (by have := h.n;omega)
  have h₄ : G.R*e.n≤G.A*G.R*e.n :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hr.le G.pa) h.n.le
  constructor <;> apply le_of_mul_le_mul_left _ h.n <;>
    linarith only [hd,hl,hu,hb,hB,h₃,h₄,(abs_le.mp hk).1,(abs_le.mp hk).2]

theorem lower_gap {e f : Ticket} {k : ℤ} {G : Grid} (he : Fits G k e)
    (hn : |e.n-f.n|≤G.K) (hw : |e.n*f.w-f.n*e.w| ≤ G.A^3*G.R*G.V) :
    |f.lower e.normIndex-e.lower e.normIndex| ≤ (G.A^3+3)*G.V := by
  have hi := lower_bounds he.toGood
  have hr := G.pr
  have hv := G.pv
  have ha := G.pt
  have h₁ := mul_le_mul_of_nonneg_left he.nr (by positivity : 0≤G.A^3*G.V)
  have h₂ := mul_le_mul (hn.trans G.kv) hi.2 (by have := he.n;omega) hv.le
  apply le_of_mul_le_mul_left _ he.n
  rw [←abs_of_pos he.n,←abs_mul]
  rw [show e.n*(f.lower e.normIndex-e.lower e.normIndex) =
      e.n*f.w-f.n*e.w-(e.n-f.n)*e.lower e.normIndex by unfold lower;ring]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg (show 0≤e.lower e.normIndex by have := he.n;omega),abs_of_pos he.n]
  linarith only [hw,h₁,h₂]

end Ticket

end ChenMoving.Box
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.Motion
section
open Finset
open scoped Classical
namespace ChenMoving.Box

def Grid.width (G : Grid) := G.A * (G.A^3+10) * G.V
def Grid.tagMax (G : Grid) := 7*G.A*G.R*G.K

theorem Grid.enough (G : Grid) : (G.A^3+3)*G.V≤G.width := by
  have ha := G.pt
  have hv := G.pv
  unfold width
  exact mul_le_mul_of_nonneg_right ((by omega : G.A^3+3 ≤ G.A^3+10).trans
    (le_mul_of_one_le_left (by positivity) G.pa)) hv.le

theorem Grid.kw (G : Grid) : G.K≤G.width := by
  apply G.kv.trans
  apply le_trans _ G.enough
  have ha := G.pt
  exact le_mul_of_one_le_left G.pv.le (by have := pow_nonneg ha.le 3;omega)

namespace Ticket

theorem last_gap {e f : Ticket} {k : ℤ} {G : Grid} (he : Fits G k e) (hf : Fits G k f)
    (hk : |k|≤G.R) (hn : |e.n-f.n|≤G.K) (hv : |e.v-f.v|≤G.K)
    (hw : |f.lower e.normIndex-e.lower e.normIndex|≤(G.A^3+3)*G.V) :
    |(f.mat k e.normIndex).d-(e.mat k e.normIndex).d|≤G.width := by
  let j := e.normIndex
  let D := (e.mat k j).d
  let F := (f.mat k j).d
  have heq : e.n*D-e.v*e.lower j=k := valid_mat he.toGood _
  have hfq : f.n*F-f.v*f.lower j=k := valid_mat hf.toGood _
  have h₁ : f.n*(F-D) =
      f.v*(f.lower j-e.lower j)- (e.v-f.v)*(e.lower j) + (e.n-f.n)*D := by
    linear_combination hfq-heq
  have h₂ : |D|≤4*G.A*G.R := by
    obtain ⟨hl,hu⟩ := mat_bounds he hk
    rw [abs_of_pos (G.pr.trans_le (show G.R≤D from hl))]
    exact hu
  have h₃ : |e.lower j|≤3*(G.A*G.R) := by
    obtain ⟨hl,hu⟩ := lower_bounds he.toGood
    have := he.n
    have hp : 0<e.lower j := by unfold j;omega
    rw [abs_of_pos hp]
    exact hu.trans (mul_le_mul_of_nonneg_left he.na (by decide))
  have h₄ := mul_le_mul hf.va hw (abs_nonneg _) ((G.pt.trans_le (show G.A≤G.A*G.R by
    exact le_mul_of_one_le_right G.pt.le (by have := G.pr;omega))).le)
  have h₅ := mul_le_mul (hv.trans G.kv) h₃ (abs_nonneg _) G.pv.le
  have h₆ := mul_le_mul (hn.trans G.kv) h₂ (abs_nonneg _) G.pv.le
  have hc := mul_le_mul_of_nonneg_right hf.nr (G.pk.trans_le G.kw).le
  change |F-D|≤G.width
  apply le_of_mul_le_mul_left _ hf.n
  rw [←abs_of_pos hf.n,←abs_mul,h₁]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_sub _ _) (le_refl _)).trans
  rw [abs_mul,abs_of_pos hf.v,abs_mul,abs_mul,abs_of_pos hf.n]
  change f.v*|f.lower j-e.lower j| ≤ _ at h₄
  unfold Grid.width at *
  linarith only [h₄,h₅,h₆,hc]

theorem motion {e f : Ticket} {k : ℤ} {G : Grid} (he : Fits G k e) (hf : Fits G k f)
    (hk : |k|≤G.R) (ht : e.t=f.t) (h : cell G e=cell G f) :
    Mat.rows G.K.natAbs G.width.natAbs (Mat.delta (matrices k (e,f))) := by
  obtain ⟨hn,hv,hw⟩ := equal_inputs he hf ht h
  have hl := lower_gap he hn hw
  unfold Mat.rows
  rw [Int.natCast_natAbs,abs_of_pos G.pk,Int.natCast_natAbs,abs_of_pos (G.pk.trans_le G.kw)]
  exact ⟨(abs_sub_comm _ _).le.trans hn,(abs_sub_comm _ _).le.trans hv,
    hl.trans G.enough,last_gap he hf hk hn hv hl⟩

end Ticket

end ChenMoving.Box
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.MotionCost
section
open Finset
open scoped Classical
namespace ChenMoving.Box

def Grid.detMax (G : Grid) := 2*G.K.natAbs*G.width.natAbs
def Grid.top (G : Grid) := (G.A * G.R).natAbs

def Grid.admissible (G : Grid) (k : ℤ) := |k| *G.width < G.R

theorem Grid.adm_weak {G : Grid} {k : ℤ} (h : G.admissible k) : |k|≤G.R :=
  le_trans (le_mul_of_one_le_right (abs_nonneg k) (by have := G.pk.trans_le G.kw;omega)) h.le

theorem Grid.small {G : Grid} : G.K.natAbs ≤ G.top := by
  apply Int.ofNat_le.mp
  unfold top
  rw [Int.natCast_natAbs,abs_of_pos G.pk,Int.natCast_natAbs,abs_of_pos (mul_pos G.pt G.pr)]
  exact G.kv.trans (G.vr.trans (le_mul_of_one_le_left G.pr.le G.pa))

namespace Mat

theorem cost_det {p : Mat × Mat} {K V : ℕ} (h : rows K V (delta p)) :
    |(delta p).det| ≤ (↑(2*K*V:ℕ):ℤ) := by
  obtain ⟨ha,hb,hc,hd⟩ := h
  unfold det
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul]
  apply (add_le_add (mul_le_mul ha hd (abs_nonneg _) (by positivity))
    (mul_le_mul hb hc (abs_nonneg _) (by positivity))).trans_eq
  push_cast
  ring

theorem cost_label {p : Mat × Mat} {G : Grid}
    (h : rows G.K.natAbs G.width.natAbs (delta p))
    (hc : |p.1.c|≤3*(G.A*G.R)) (hd : |p.1.d|≤4*G.A*G.R) :
    |(label p).a| ≤ (G.tagMax.natAbs:ℤ) := by
  obtain ⟨h₁,h₂,_,_⟩ := h
  rw [Int.natCast_natAbs,abs_of_pos G.pk] at h₁ h₂
  change |(delta p).a*p.1.d+(delta p).b*(-p.1.c)|≤_
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_neg,Int.natCast_natAbs]
  apply (add_le_add (mul_le_mul h₁ hd (abs_nonneg _) G.pk.le)
    (mul_le_mul h₂ hc (abs_nonneg _) G.pk.le)).trans
  apply le_trans _ (le_abs_self _)
  exact le_of_eq (by unfold Grid.tagMax;ring)

end Mat

namespace Ticket

theorem label_le {e f : Ticket} {G : Grid} {k : ℤ} (h : Fits G k e)
    (hk : |k|≤G.R) (hm : Mat.rows G.K.natAbs G.width.natAbs (Mat.delta (matrices k (e,f)))) :
    |(Mat.label (matrices k (e,f))).a| ≤ (G.tagMax.natAbs:ℤ) := by
  apply Mat.cost_label hm
  · obtain ⟨hl,hu⟩ := lower_bounds h.toGood
    change |e.lower e.normIndex|≤_
    rw [abs_of_pos (by have := h.n;omega : 0<e.lower e.normIndex)]
    exact hu.trans (mul_le_mul_of_nonneg_left h.na (by decide))
  · obtain ⟨hl,hu⟩ := mat_bounds h hk
    change |(e.mat k e.normIndex).d|≤_
    rwa [abs_of_pos (G.pr.trans_le hl)]

theorem away {e : Ticket} {G : Grid} {k : ℤ} (h : Fits G k e)
    (hk : G.admissible k) : Mat.away k G.K.natAbs G.width.natAbs (e.mat k e.normIndex) := by
  have hh := (mat_bounds h (Grid.adm_weak hk)).1
  unfold Mat.away
  rw [Nat.cast_max,Int.natCast_natAbs,Int.natCast_natAbs,abs_of_pos G.pk,
    abs_of_pos (G.pk.trans_le G.kw),max_eq_right G.kw]
  exact lt_min (lt_of_lt_of_le hk (h.nr.trans (le_abs_self _)))
    (lt_of_lt_of_le hk (hh.trans (le_abs_self _)))

end Ticket

end ChenMoving.Box
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TierCount
section
open Finset
open scoped Classical
namespace ChenMoving.Box

def Grid.need (G : Grid) (k : ℤ) :=
  max (Mat.costArg G.tagMax.natAbs G.detMax k)
    (Mat.singularArg k G.K.natAbs G.width.natAbs)

def Grid.extra (G : Grid) (k : ℤ) (D : ℕ) :=
  Mat.offCost k G.tagMax.natAbs G.detMax D G.top G.K.natAbs G.width.natAbs

def Grid.basic (G : Grid) (k : ℤ) (D : ℕ) := (2*G.top+1)^2 + G.extra k D

namespace Ticket

theorem single_count {U : Finset Ticket} {k : ℤ} {G : Grid}
    (hk : k≠0) (h : ∀ e∈U,Fits G k e)
    (ht : ∀ e∈U,∀ f∈U, e.t=f.t ∧ tier k e=tier k f) :
    U.card ≤ (2*G.top+1)^2 := by
  rw [sq,←card_cube,←card_product]
  apply card_le_card_of_injOn (fun e : Ticket => (e.n,e.v))
  · intro e he
    have hx := h e he
    change (e.n,e.v)∈cube G.top ×ˢ cube G.top
    simp only [mem_product,mem_cube,Grid.top,Int.natCast_natAbs,abs_of_pos hx.n,abs_of_pos hx.v]
    exact ⟨hx.na.trans (le_abs_self _),hx.va.trans (le_abs_self _)⟩
  · intro e he f hf heq
    exact tier_inj hk (h e he).toGood (h f hf).toGood (Prod.mk.inj heq).1 (Prod.mk.inj heq).2
      (ht e he f hf).1 (ht e he f hf).2

theorem stratum {U : Finset Ticket} {k : ℤ} {G : Grid} {D : ℕ}
    (hk : k≠0) (hg : G.admissible k) (hd : Mat.tauBound (G.need k) D)
    (h : ∀ e∈U,Fits G k e)
    (ht : ∀ e∈U,∀ f∈U, e.t=f.t ∧ tier k e=tier k f) :
    (pairs U (cell G)).card ≤ G.basic k D := by
  let V := pairs U (cell G)
  let W := V.filter (fun p => ¬p.1=p.2)
  have hi (e) (he : e∈U) (f) (hf : f∈U) (hn : e.n=f.n) (hv : e.v=f.v) : e=f :=
    tier_inj hk (h e he).toGood (h f hf).toGood hn hv (ht e he f hf).1 (ht e he f hf).2
  have hf (p) (hp : p∈W) := mem_pairs.mp (mem_filter.mp hp).1
  unfold Grid.basic
  rw [←card_filter_add_card_filter_not (s:=pairs U (cell G)) (fun p => p.1=p.2)]
  apply Nat.add_le_add
  · refine le_trans ?_ (single_count hk h ht)
    apply card_le_card_of_injOn Prod.fst
    · exact fun _ hp => (mem_pairs.mp (mem_filter.mp hp).1).1
    · exact fun _ hp _ hq he => Prod.ext he ((mem_filter.mp hp).2.symm.trans
        (he.trans (mem_filter.mp hq).2))
  change W.card ≤ _
  have hin : Set.InjOn (matrices k) (↑W) := by
    intro p hp q hq he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    exact Prod.ext
      (hi _ (hf p hp).1 _ (hf q hq).1 (congrArg Mat.a h₁) (congrArg Mat.b h₁))
      (hi _ (hf p hp).2.1 _ (hf q hq).2.1 (congrArg Mat.a h₂) (congrArg Mat.b h₂))
  rw [←card_image_of_injOn hin]
  have hm (p) (hp : p∈W) :=
    motion (h _ (hf p hp).1) (h _ (hf p hp).2.1) (Grid.adm_weak hg)
      (ht _ (hf p hp).1 _ (hf p hp).2.1).1 (hf p hp).2.2
  unfold Grid.extra
  apply Mat.off_bound hk Grid.small hd
  all_goals
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    obtain ⟨h₁,h₂,_⟩ := hf p hp
  · exact valid_mat (h _ h₁).toGood _
  · exact valid_mat (h _ h₂).toGood _
  · intro he
    exact (mem_filter.mp hp).2 (hi _ h₁ _ h₂ (congrArg Mat.a he) (congrArg Mat.b he))
  · change |p.1.n|≤(G.top:ℤ)
    rw [Grid.top,Int.natCast_natAbs,abs_of_pos (h _ h₁).n]
    exact (h _ h₁).na.trans (le_abs_self _)
  · exact away (h _ h₁) hg
  · exact hm p hp
  · exact label_le (h _ h₁) (Grid.adm_weak hg) (hm p hp)
  · exact Mat.cost_det (hm p hp)
end Ticket

end ChenMoving.Box
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TicketCount
section
open Finset
open scoped Classical
namespace ChenMoving.Box

def Grid.labelBound (G : Grid) := (G.A*G.S).natAbs

def Grid.gridCost (G : Grid) (k : ℤ) (D L B : ℕ) :=
  ((2*G.labelBound+1)*(2*L+1))^2*G.basic k D*(2*B+1)^3

namespace Ticket
def Near (G : Grid) (B : ℕ) (e f : Ticket) : Prop :=
  |e.n^2*e.t-f.n^2*f.t|≤(B:ℤ)*(G.K*G.R*G.S) ∧
  |e.v^2*e.t-f.v^2*f.t|≤(B:ℤ)*(G.K*G.R*G.S) ∧
  |e.sep f|≤(B:ℤ)*(G.R*G.S*G.V)

theorem Near.symm {e f : Ticket} {G : Grid} {B : ℕ} (h : Near G B e f) :
    Near G B f e := by
  unfold Near sep at *
  rw [abs_sub_comm (f.n^2*f.t),abs_sub_comm (f.v^2*f.t),abs_sub_comm (f.a*e.w)]
  exact h

theorem nearby_count {Z : Finset (Ticket × Ticket)} {k : ℤ} {G : Grid} {D L B : ℕ}
    (hk : k≠0) (hg : G.admissible k) (hd : Mat.tauBound (G.need k) D)
    (h : ∀ p∈Z, Fits G k p.1 ∧ Fits G k p.2)
    (hl : ∀ p∈Z, |tier k p.1|≤(L:ℤ) ∧ |tier k p.2|≤(L:ℤ))
    (hn : ∀ p∈Z, Near G B p.1 p.2) :
    Z.card ≤ G.gridCost k D L B := by
  let U := Z.image Prod.fst ∪ Z.image Prod.snd
  have hu (e) (he : e∈U) : Fits G k e ∧ |tier k e|≤(L:ℤ) := by
    rcases mem_union.mp he with h₁|h₂
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp h₁
      exact ⟨(h p hp).1,(hl p hp).1⟩
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp h₂
      exact ⟨(h p hp).2,(hl p hp).2⟩
  let H := cube B ×ˢ (cube B ×ˢ cube B)
  let C := cube G.labelBound ×ˢ cube L
  have hC (e) (he : e∈U) : (e.t,tier k e)∈C := by
    obtain ⟨hs,ht⟩ := hu e he
    apply mem_product.mpr
    exact ⟨mem_cube.mpr (by rw [abs_of_pos hs.t,Grid.labelBound,Int.natCast_natAbs]
                            exact hs.ta.trans (le_abs_self _)),mem_cube.mpr ht⟩
  have he : (pairs U (cell G)).card ≤ C.card^2 * G.basic k D := by
    apply pair_cost U (cell G) (fun e => (e.t,tier k e)) C hC
    intro c _
    exact stratum hk hg hd (fun e he => (hu _ (mem_filter.mp he).1).1)
      (fun _ he _ hf => Prod.mk.inj ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm))
  have hz (p) (hp : p∈Z) : cell G p.2-cell G p.1∈H := by
    obtain ⟨h₁,h₂,h₃⟩ := (hn p hp).symm
    obtain ⟨ha,hb,hc⟩ := cell_distance (h p hp).2 (h p hp).1 (Nat.cast_nonneg _) h₁ h₂ h₃
    exact mem_product.mpr ⟨mem_cube.mpr ha,mem_product.mpr ⟨mem_cube.mpr hb,mem_cube.mpr hc⟩⟩
  apply (nearby U (cell G) H Z (fun p hp => ⟨mem_union_left _ (mem_image_of_mem _ hp),
    mem_union_right _ (mem_image_of_mem _ hp)⟩) hz).trans
  apply (Nat.mul_le_mul_right H.card he).trans_eq
  simp only [H,C,card_product,card_cube,Grid.gridCost]
  ring
end Ticket

end ChenMoving.Box
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.Proximity
section
open Finset
open scoped Classical
namespace ChenMoving.Box

namespace Lift
structure Inside (G : Grid) (k : ℤ) (p : Lift) : Prop extends Data k p where
  nr : G.R≤p.n
  vr : G.R≤p.v
  ts : G.S≤p.t
  ss : G.S≤p.s
  na : p.n≤G.A*G.R
  va : p.v≤G.A*G.R
  ta : p.t≤G.A*G.S
  sa : p.s≤G.A*G.S

theorem Inside.fits {G : Grid} {k : ℤ} {p : Lift} (h : Inside G k p) (j : ℤ) :
    Ticket.Fits G k (p.view j) :=
  ⟨h.toData.view_good j,h.nr,h.vr,h.ts,h.na,h.va,h.ta⟩

def Close (G : Grid) (k : ℤ) (B : ℕ) (p : Lift × Lift) : Prop :=
  |p.1.n^2*p.1.t*p.1.s-p.2.n^2*p.2.t*p.2.s|≤(B:ℤ)*(G.K*G.R*G.S)*G.S ∧
  |p.1.v^2*p.1.t*p.1.s-p.2.v^2*p.2.t*p.2.s|≤(B:ℤ)*(G.K*G.R*G.S)*G.S ∧
  |cross p|≤(B:ℤ)*(G.R*G.V) ∧
  |k*(p.1.size-p.2.size)|<p.1.a*p.2.a

def enlarge (G : Grid) (B : ℕ) := B*G.A.natAbs

theorem cancel_s {G : Grid} {k : ℤ} {B : ℕ} {p : Lift × Lift}
    (h : Inside G k p.1) (hs : p.1.s=p.2.s) (x y : ℤ)
    (hw : |x*p.1.s-y*p.2.s|≤(B:ℤ)*(G.K*G.R*G.S)*G.S) :
    |x-y|≤(↑(enlarge G B):ℤ)*(G.K*G.R*G.S) := by
  rw [←hs,←sub_mul,abs_mul,abs_of_pos h.s] at hw
  apply le_of_mul_le_mul_right _ h.s
  apply hw.trans
  rw [enlarge,Nat.cast_mul,Int.natCast_natAbs,abs_of_pos G.pt]
  have hy := G.pk;have hr := G.pr;have ht := G.ps
  exact mul_le_mul (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (Nat.cast_nonneg B) G.pa)
    (by positivity)) h.ss ht.le (by have := G.pt;positivity)

theorem close_project {G : Grid} {k : ℤ} {B : ℕ} {p : Lift × Lift}
    (h : Inside G k p.1) (hs : p.1.s=p.2.s) (hc : Close G k B p) :
    Ticket.Near G (enlarge G B) (project p).1 (project p).2 := by
  refine ⟨cancel_s h hs _ _ hc.1,cancel_s h hs _ _ hc.2.1,?_⟩
  rw [project_sep,scaled hs,abs_mul,abs_of_pos h.s,enlarge,Nat.cast_mul,
    Int.natCast_natAbs,abs_of_pos G.pt]
  exact (mul_le_mul h.sa hc.2.2.1 (abs_nonneg _) (mul_nonneg G.pt.le G.ps.le)).trans_eq (by ring)

theorem close_multiple {G : Grid} {k : ℤ} {B : ℕ} {p : Lift × Lift}
    (h : Inside G k p.1) (h' : Inside G k p.2) (hs : p.1.s=p.2.s) (hc : Close G k B p) :
    |multiple p| ≤ (↑(enlarge G B):ℤ)*(p.1.a*p.2.a) := by
  have hw := (close_project h hs hc).2.2
  rw [project_sep] at hw
  apply hw.trans
  have ha : G.R*G.S≤p.1.a := (h.fits 0).lo
  have hb : G.R*G.S≤p.2.a := (h'.fits 0).lo
  have h₁ : G.R≤G.R*G.S := le_mul_of_one_le_right G.pr.le (by have := G.ps;omega)
  exact mul_le_mul_of_nonneg_left (mul_le_mul ha (G.vr.trans (h₁.trans hb)) G.pv.le h.toData.pa.le)
    (Nat.cast_nonneg _)

theorem both_le (U : Finset (Lift × Lift)) :
    (U.image both).card≤(U.image project).card := by
  let g := fun p : Ticket × Ticket => (p.1.cut,p.2.cut)
  have he : (U.image project).image g=U.image both := by
    rw [image_image]
    apply image_congr
    intro p _
    simp only [Function.comp_apply,g,project,both,cut_view]
  rw [←he]
  exact card_image_le
end Lift

end ChenMoving.Box
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.GridCount
section
open Finset
open scoped Classical
namespace ChenMoving.Box

namespace Lift

def complexity (G : Grid) (k : ℤ) (B D J P : ℕ) :=
  let Q := enlarge G B
  collisionCost (2*G.labelBound+1) D J Q P
    (G.gridCost k D (k.natAbs*(Q+1)) Q)

theorem projection_bound {U : Finset (Lift × Lift)} {G : Grid} {k : ℤ} {D B : ℕ}
    (hk : k≠0) (hg : G.admissible k) (hd : Mat.tauBound (G.need k) D)
    (h : ∀ p∈U, Inside G k p.1 ∧ Inside G k p.2 ∧ p.1.s=p.2.s ∧ Close G k B p) :
    (U.image both).card ≤ G.gridCost k D (k.natAbs*(enlarge G B+1)) (enlarge G B) := by
  apply (both_le U).trans
  apply Ticket.nearby_count hk hg hd
  all_goals
    intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    obtain ⟨h₁,h₂,hs,hc⟩ := h p hp
  · exact ⟨h₁.fits _,h₂.fits _⟩
  · refine ⟨Ticket.Good.tier_le (h₁.fits _).toGood ?_,
      Ticket.Good.tier_le (h₂.fits _).toGood (view_right h₁.toData h₂.toData
        (close_multiple h₁ h₂ hs hc))⟩
    exact (view_le h₁.toData).trans (le_mul_of_one_le_left h₁.toData.pa.le
      (by push_cast;omega))
  · exact close_project h₁ hs hc

theorem energy {β : Type*} {U : Finset Lift} {G : Grid} {k : ℤ} {D B J M : ℕ}
    (f : Lift → β) (hk : k≠0) (hg : G.admissible k)
    (hd : Mat.tauBound (max (G.need k) M) D)
    (h : ∀ p∈U, Inside G k p)
    (hj : ∀ p∈U, |level k p|≤(J:ℤ))
    (hm : ∀ p∈U, p.size.natAbs≤M)
    (hv : ∀ p∈together U f, (multiple p).natAbs≤M)
    (hc : ∀ p∈together U f,Close G k B p) :
    (pairs U f).card ≤ complexity G k B D J U.card := by
  have hh (p) (hp : p∈together U f) : Inside G k p.1 ∧ Inside G k p.2 ∧
      p.1.s=p.2.s ∧ Close G k B p := by
    obtain ⟨h₁,h₂,_,h₃⟩ := together_iff.mp hp
    exact ⟨h _ h₁,h _ h₂,h₃,hc p hp⟩
  have hs (p) (hp : p∈U) : p.s ∈ cube G.labelBound := by
    rw [mem_cube,Grid.labelBound,Int.natCast_natAbs,abs_of_pos (h p hp).s]
    exact (h p hp).sa.trans (le_abs_self _)
  have hQ (p) (hp : p∈together U f) : |quotient p|≤(↑(enlarge G B):ℤ) := by
    obtain ⟨h₁,h₂,hs,hc⟩ := hh p hp
    exact ediv_bound (mul_pos h₁.toData.pa h₂.toData.pa) (close_multiple h₁ h₂ hs hc)
  have hl : Mat.tauBound M D := fun n hn => hd n (le_max_of_le_right hn)
  have hp : Mat.tauBound (G.need k) D := fun n hn => hd n (le_max_of_le_left hn)
  have he := joint_count U f hk hl _ hs (fun p hu => (h p hu).toData) le_rfl
    (fun p hx => (hc p hx).2.2.2) hm hv hQ hj (projection_bound hk hg hp hh)
  rw [card_cube] at he
  exact he
end Lift

end ChenMoving.Box
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PinData
section
open Finset
open scoped Classical
namespace ChenMoving.Box

namespace Pin
open Ticket Lift

def root (k : ℤ) (e : Ticket) := (e.v-e.n)/k

structure Natural (k d R : ℤ) (p : Lift) : Prop extends Lift.Data (k*d) p where
  cert : ∃ r m : ℤ, R≤r ∧ p.v=p.n+k*r ∧ p.n*m-r*(p.s*p.c)=d ∧ p.t*p.d=p.s*p.c+k*m

def group (p : Lift) := p.s.gcd p.t

structure Mark (k d R : ℤ) (e : Ticket) : Prop where
  main : Good (k*d) e
  lo : R≤root k e
  shift : e.v=e.n+k*root k e
  reduced : e.n ∣ d+root k e*e.w

variable {G : Grid} {d k R H : ℤ} {p q : Lift} {e f : Ticket}
  {B D M L J g : ℕ}

theorem Natural.view (h : Natural k d R p) (hk : 0<k) (z : ℤ) :
    Mark k d R (p.view z) := by
  obtain ⟨r,m,hr,hv,hm,_⟩ := h.cert
  have H : root k (p.view z)=r := by
    simp [root,Lift.view,hv,Int.mul_ediv_cancel_left _ hk.ne']
  refine ⟨Lift.Data.view_good h.toData z,H.symm ▸ hr,by rw [H];exact hv,?_⟩
  rw [H]
  refine ⟨m-r*p.t*z,?_⟩
  change d+r*(p.s*p.c-p.n*p.t*z)=p.n*(m-r*p.t*z)
  linear_combination -hm

theorem Natural.group_dvd (h : Natural k d R p) : group p ∣ (k*d).natAbs := by
  apply Int.natCast_dvd.mp
  rw [←h.det]
  apply dvd_sub
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Int.gcd_dvd_right p.s p.t) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Int.gcd_dvd_left p.s p.t) _) _

theorem Natural.group_pos (h : Natural k d R p) : 0<group p := by
  have hd : (group p:ℤ) ∣ p.s := Int.gcd_dvd_left _ _
  apply Nat.pos_of_ne_zero
  intro he
  rw [he,Nat.cast_zero,zero_dvd_iff] at hd
  exact h.s.ne' hd

theorem Natural.strip (h : Natural k d R p)
    {z : ℤ} (hz : p.a ∣ p.s*z) : p.a ∣ (group p:ℤ)*d*z := by
  obtain ⟨r,m,_,_,hm,_⟩ := h.cert
  have hn : p.n ∣ d*z := by
    obtain ⟨w,hw⟩ := hz
    unfold Lift.a at hw
    refine ⟨m*z-r*p.c*p.t*w,?_⟩
    linear_combination -z*hm-r*p.c*hw
  unfold group
  rw [Int.gcd_eq_gcd_ab]
  obtain ⟨w,hw⟩ := hz
  obtain ⟨y,hy⟩ := hn
  refine ⟨p.s.gcdA p.t*d*w + p.s.gcdB p.t*y,?_⟩
  unfold Lift.a at *
  linear_combination p.s.gcdA p.t*d*hw+p.s.gcdB p.t*p.t*hy

theorem Mark.strip (h : Mark k d R e) {z : ℤ} (hn : e.n∣root k e*z)
    (ha : e.a∣e.v*z) : e.a∣d*z := by
  obtain ⟨w,hw⟩ := h.reduced
  obtain ⟨v,hv⟩ := hn
  obtain ⟨u,hu⟩ := ha
  obtain ⟨x,hx⟩ := h.main.main
  unfold Ticket.a at hx hu ⊢
  rw [h.shift] at hx hu
  have H : e.w+k*w=e.t*x := by
    apply mul_left_cancel₀ h.main.n.ne'
    linear_combination hx - k*hw
  have U : z+k*v=e.t*u := by
    apply mul_left_cancel₀ h.main.n.ne'
    linear_combination hu - k*hv
  refine ⟨w*u-x*v,?_⟩
  linear_combination z*hw-e.w*hv+e.n*w*U-e.n*v*H
end Pin

end ChenMoving.Box
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PinRecover
section
open Finset
open scoped Classical
namespace ChenMoving.Box

namespace Pin
open Ticket Lift

variable {G : Grid} {d k R H : ℤ} {p q : Lift} {e f : Ticket}
  {B D M L J g : ℕ}

theorem restore {a b D : ℤ} (h : D ∣ a-b) (he : a/D=b/D) : a=b := by
  have hm := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h)
  exact (Int.emod_add_mul_ediv a D).symm.trans
    ((by rw [he,hm];exact Int.emod_add_mul_ediv _ _) : _ = _)

theorem Mark.inj (hd : d≠0) (he : Mark k d R e) (hf : Mark k d R f)
    (hn : e.n=f.n) (hv : e.v=f.v) (ht : e.t=f.t) (hz : tier d e=tier d f) : e=f := by
  have hr : root k e=root k f := by rw [root,root,hn,hv]
  have ha : e.a=f.a := by rw [Ticket.a,Ticket.a,hn,ht]
  unfold tier at hz
  rw [←ha] at hz
  refine Ticket.ext hn hv ht (mul_left_cancel₀ hd (restore ?_ hz))
  rw [←mul_sub]
  apply he.strip
  · have hh := hf.reduced
    rw [←hn,←hr] at hh
    simpa only [mul_sub,add_sub_add_left_eq_sub] using dvd_sub he.reduced hh
  · have hh := hf.main.main
    rw [←ha,←hv] at hh
    simpa only [mul_sub,add_sub_add_left_eq_sub] using dvd_sub he.main.main hh

theorem Natural.restore (hp : Natural k d R p) (hq : Natural k d R q)
    (hd : d≠0) (h : p.ticket=q.ticket) (hs : p.s=q.s)
    (he : level ((group p:ℤ)*d) p=level ((group p:ℤ)*d) q) : p=q := by
  obtain ⟨hn,hv,ht,ha,hm⟩ := same_row h
  have hw := hp.group_pos
  have hg : (group p:ℤ)*d≠0 := mul_ne_zero (by positivity) hd
  rw [←hs,←mul_sub] at hm
  unfold level at he
  rw [←ha] at he
  have hc : p.c=q.c := mul_left_cancel₀ hg
    (Pin.restore (by rw [←mul_sub];exact hp.strip hm) he)
  have hx := hp.det.trans hq.det.symm
  rw [value,value,b,b,←ha,←hv,←hs,←hc] at hx
  exact Lift.ext hn hv ht hs hc (mul_left_cancel₀ hp.toData.pa.ne' (sub_left_inj.mp hx))

theorem recover {p q : Lift × Lift} (hd : d≠0)
    (hp : Natural k d R p.1) (hq : Natural k d R q.1)
    (hp' : Natural k d R p.2) (hq' : Natural k d R q.2)
    (hs : p.1.s=p.2.s) (hs' : q.1.s=q.2.s)
    (h : both p=both q) (he : quotient p=quotient q) (h₁ : p.1.s=q.1.s)
    (h₂ : level ((group p.1:ℤ)*d) p.1=level ((group p.1:ℤ)*d) q.1) : p=q := by
  have hm := recover_multiple h he
  rw [scaled hs,scaled hs',←h₁] at hm
  have eq := mul_left_cancel₀ hp.s.ne' hm
  obtain ⟨ht,ht'⟩ := Prod.mk.inj h
  have e := hp.restore hq hd ht h₁ h₂
  obtain ⟨hn,hv,ht,hA,_⟩ := same_row ht'
  unfold cross at eq
  rw [←e,←hA] at eq
  have hc := mul_left_cancel₀ hp.toData.pa.ne' (sub_left_inj.mp eq)
  have hu := hs.symm.trans (h₁.trans hs')
  have hx := hp'.det.trans hq'.det.symm
  rw [value,value,b,b,←hA,←hv,←hu,←hc] at hx
  exact Prod.ext e (Lift.ext hn hv ht hu hc
    (mul_left_cancel₀ hp'.toData.pa.ne' (sub_left_inj.mp hx)))
end Pin

end ChenMoving.Box
end
