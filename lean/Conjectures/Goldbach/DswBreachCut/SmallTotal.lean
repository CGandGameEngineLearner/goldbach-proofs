import Conjectures.Goldbach.DswBreachCut.SharpMoment

/- TrivialEstimate -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Switch
open DswBreach.Cells DswBreach.Flags DswBreach.DualRows
open OddTwin OddTwin.Char3ReflectionEngine
variable {F : Type} [Field F] {P S E B I C D J a b x y : F[X]} {L : Form F[X]}
variable {i j k d z H r n : ℕ}

open FruitG1.LeftGram FruitG1.Cusp FruitG1.Selberg FruitG1.Dispersion
variable {s : Fin k → F} {μ ν G A R Y : F[X]} {l m : ℕ}

variable [Fintype F] {T : Finset F[X]} {g : Mat F[X]} {K : ℕ}

variable {w : Cut F} {h : Split L a b w} {U Z f : F[X]}


namespace Central
open FruitG1.Collapse Reciprocal Roof
variable {N : ℕ} {p : F[X]}

open DswBreach.Duplicates

lemma indicators_bound (hk : lossAt F N K) (hz : Z ≠ 0) (hn : Z.natDegree ≤ N)
    (G : F[X]) (j : ℕ) :
    |indicators G j Z| ≤ K := by
  rw [indic_sum,sum_boole,Nat.abs_cast]
  apply Nat.cast_le.mpr
  apply le_trans _ (hk Z hz hn)
  refine card_le_card fun J hJ => ?_
  obtain ⟨hm,hv⟩ := mem_filter.mp hJ
  exact (mem_monicDivisors_iff hz).mpr ⟨(mem_monics.mp hm).1,(dvd_mul_left J G).trans hv⟩

variable (Q : Quad F)

lemma point_bound (hk : lossAt F N K) (hg : G.Monic) (hs : Q.S ≠ 0)
    (hs' : Q.S.natDegree ≤ N) (hn : G.natDegree+l ≤ N)
    (h : Q.height i j z n) (hz : z+n ≤ N) (e : Quad.Point F i j) :
    |Q.deviationAt G z l e| ≤ (K:ℝ)+K^3 := by
  rw [Quad.deviationAt]
  refine (abs_sub ..).trans (add_le_add ?_ (uniform_bias Q hk hg hs hs' hn))
  split
  next he =>
    have ht := (mem_lt_iff he.2).mp (h e)
    exact indicators_bound hk he.2 (by omega) _ _
  simp

lemma rough_bound (hk : lossAt F N K) (hg : G.Monic) (hs : Q.S ≠ 0)
    (hs' : Q.S.natDegree ≤ N) (hn : G.natDegree+l ≤ N)
    (h : Q.height i j z n) (hz : z+n ≤ N) :
    |Q.high G i j z n+Q.central G i j z l n| ≤
      (Fintype.card F:ℝ)^(i+j)*((K:ℝ)+K^3) := by
  rw [← Q.break_sum h]
  apply le_trans (abs_sum_le_sum_abs ..)
  apply le_trans (sum_le_card_nsmul _ _ _ (fun e _ => point_bound Q hk hg hs hs' hn h hz e))
  simp [Quad.Point,card_V,pow_add,mul_add]

namespace Atlas
variable {t : Fin k → F} {p : Atlas h D s t d} {δ ζ : ℕ}
open Block

structure WeakLayout (p : Block h D μ ν s t d) (i j z n : ℕ) : Prop where
  li : i+p.leadL.natDegree = d
  lj : j+p.leadR.natDegree = d
  ceiling : k+d+d ≤ z+n+p.divisor.natDegree

structure WeakSize (p : Atlas h D s t d) (G : F[X]) (z δ H ζ l i j m r n : ℕ) : Prop where
  block_eq : ∀ μ ν, WeakLayout (p.block μ ν) i j ζ n
  origin : z = (G*factor w).natDegree+l
  norm : z = (factor w).natDegree+ζ
  level : δ+H = z
  left : δ = i+h.left.natDegree
  right : δ = j+h.right.natDegree
  um : m+(horizontal h).natDegree = d+1
  vm : r+(vertical h).natDegree = d+1
  ample : min i j ≤ min m r


lemma WeakSize.strict (v : p.WeakSize G z δ H ζ l i j m r n)
    (he : ∀ μ ν, k+d+d = ζ+n+(p.block μ ν).divisor.natDegree) :
    p.Size G z δ H ζ l i j m r n := by
  refine ⟨fun μ ν => ?_,v.origin,v.norm,v.level,v.left,v.right,v.um,v.vm,v.ample⟩
  exact ⟨(v.block_eq μ ν).li,(v.block_eq μ ν).lj,he μ ν⟩

lemma loose_gap (o : p.WeakSize G z δ H ζ l i j m r n)
    (hd : D.Monic) (hs : shapeAt L s t) (hg : G.Monic)
    (u : V F m) (v : V F r) (μ ν : F[X]) :
    p.gap G z δ H u.val v.val μ ν =
      ((p.form u.val v.val μ ν).high G i j ζ n +
        (p.form u.val v.val μ ν).central G i j ζ l n)*(Fintype.card F:ℝ)^(H+H) := by
  have hA := o.block_eq μ ν
  have hu : horizontal h*u.val ∈ V F (d+1) :=
    LT_mono o.um.le ((mul_lt_iff (horizontal_monic h).ne_zero _ _).mpr u.property)
  have hv : vertical h*v.val ∈ V F (d+1) :=
    LT_mono o.vm.le ((mul_lt_iff (vertical_monic h).ne_zero _ _).mpr v.property)
  have he := (p.block μ ν).height hd hs hA.li.le hA.lj.le hu hv hA.ceiling
  exact ((p.block μ ν).params u.val v.val).decompose hs.1 hg o.origin o.level o.left o.right
    o.norm he

lemma trivial_cut (o : p.WeakSize G z δ H ζ l i j m r n)
    (hd : D.Monic) (hs : shapeAt L s t) (hg : G.Monic)
    (hk : p.Window G N K m r n l) (hz : ζ+n ≤ N)
    (u : V F m) (v : V F r) (μ ν : F[X]) :
    |p.gap G z δ H u.val v.val μ ν| ≤
      (Fintype.card F:ℝ)^(i+j+H+H)*((K:ℝ)+K^3) := by
  have ha := o.block_eq μ ν
  have hu : horizontal h*u.val ∈ V F (d+1) :=
    LT_mono o.um.le ((mul_lt_iff (horizontal_monic h).ne_zero _ _).mpr u.property)
  have hv : vertical h*v.val ∈ V F (d+1) :=
    LT_mono o.vm.le ((mul_lt_iff (vertical_monic h).ne_zero _ _).mpr v.property)
  have hh := (p.block μ ν).height hd hs ha.li.le ha.lj.le hu hv ha.ceiling
  have h1 := ((p.block μ ν).params u.val v.val).s_ne hd hs.1
  have h2 := hk.full
  rw [loose_gap o hd hs hg,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (Fintype.card F:ℝ)^(H+H))]
  apply le_trans (mul_le_mul_of_nonneg_right
    (rough_bound _ hk.loss hg h1 hk.quad (l := l) (by omega) hh hz) (by positivity))
  simp only [pow_add]
  exact le_of_eq (by ring)


def plain (q K : ℝ) (i j m r rd H : ℕ) :=
  q^(rd+rd+m+r) * (q^(i+j+H+H)*(K+K^3))^2

lemma square_of_abs {a b : ℝ} (h : |a| ≤ b) : a^2 ≤ b^2 :=
  (sq_abs a).ge.trans (pow_le_pow_left₀ (abs_nonneg _) h 2)

lemma trivial_sum (o : p.WeakSize G z δ H ζ l i j m r n)
    (hd : D.Monic) (hs : shapeAt L s t) (hg : G.Monic)
    (hk : p.Window G N K m r n l) (hz : ζ+n ≤ N) :
    (∑ μ : V F D.natDegree, ∑ ν : V F D.natDegree, ∑ u ∈ nz F m, ∑ v ∈ nz F r,
      (p.gap G z δ H u.val v.val μ.val ν.val)^2) ≤
      plain (Fintype.card F) K i j m r D.natDegree H := by
  apply le_trans (sum_le_sum fun (μ : V F D.natDegree) _ => sum_le_sum fun (ν : V F D.natDegree) _ =>
    sum_le_sum (s := nz F m) fun u _ => sum_le_sum (s := nz F r) fun v _ => square_of_abs (trivial_cut o hd hs hg hk hz u v μ.val ν.val))
  simp only [sum_const,nsmul_eq_mul,card_univ,card_V,Nat.cast_pow,plain,pow_add,mul_assoc]
  have h1 : ((nz F m).card:ℝ) ≤ (Fintype.card F:ℝ)^m := by
    exact_mod_cast (card_le_univ (nz F m)).trans_eq (card_V ..)
  have h2 : ((nz F r).card:ℝ) ≤ (Fintype.card F:ℝ)^r := by
    exact_mod_cast (card_le_univ (nz F r)).trans_eq (card_V ..)
  gcongr

end Atlas
end Central
end DswBreach.Switch
end
end

/- Ledger -/
section
noncomputable section
namespace DswBreach.Switch.Ledger
open Roof.Block Reciprocal


structure Layout (H δ x M : ℕ) : Prop where
  spread : 4*x ≤ δ+M
  one : 12*x+δ ≤ 2*H+3*M
  two : 14*x+3*δ ≤ 4*H+3*M
  point : 5*x ≤ δ+2*M
  size : x ≤ H

structure Data where
  H : ℕ
  δ : ℕ
  x : ℕ
  M : ℕ
  r : ℕ
  p : ℕ
  g : ℕ
  k : ℕ
  s : ℕ
  I : ℕ
  B : ℕ
  C : ℕ
  U : ℕ
  i : ℕ
  j : ℕ
  l : ℕ
  m : ℕ
  v : ℕ
  n : ℕ
  setup : Layout H δ (x-H) M
  gr : g ≤ r
  key : k+2*r+1 = x
  depth : p+s = k
  left : i+I+B = δ
  right : j+I+C = δ
  full : l+g+I+B+C+U = H+δ
  horiz : m+I+C+U+r = δ+x
  vert : v+I+B+U+r = δ+x
  height : n = δ+x-(H+I+1)
  cut : U ≤ s

namespace Data
variable (w : Data)

def benefit := 3*w.I+2*w.B+2*w.C+2*w.U

def base := 2*(w.i+w.j)+w.m+w.v+2*w.r

def weight := 4*w.H+w.k+w.s+3*w.I+w.B+w.C

def cap := 4*(w.H+w.δ)+w.k+2*w.H+(w.δ+w.x)+w.M

def hard := w.benefit+2*w.r+w.p+w.M+2*w.H < w.δ+2*w.x

def widthExtra := w.r-(w.g+(w.x-w.H))
def loss := (w.g+w.n+w.n-w.m)+(w.g+w.n+w.n-w.v)
def top := min (min w.i w.j) (min w.l (w.n-w.p-2))
def mid := min (min w.i w.m) (min w.l w.n)

lemma balance :
    w.base+w.weight+w.benefit+2*w.r+w.p+w.M+2*w.H+1 = w.cap+w.δ+2*w.x := by
  unfold base weight benefit cap
  have := w.key
  have := w.depth
  have := w.left
  have := w.right
  have := w.horiz
  have := w.vert
  omega

lemma easy (h : ¬ w.hard) : w.base+w.weight ≤ w.cap := by
  unfold hard at h
  have := w.balance
  omega

lemma width_sum :
    aliases w.g w.n w.n w.r w.i w.j ≤ 2*w.g+2*(w.x-w.H)+w.B+w.C+w.widthExtra := by
  rw [aliases,width_form,plus_form,plus_form]
  unfold widthExtra
  have := w.height
  have := w.left
  have := w.right
  omega

lemma width_loss (h : w.hard) :
    4*(w.x-w.H)+w.g+2*w.widthExtra+w.loss ≤ w.δ+w.M+4*w.r+w.I+2*w.U := by
  unfold hard benefit at h
  have h₁ := w.setup.spread
  have h₂ := w.setup.one
  have h₃ := w.setup.two
  have hg := w.gr
  have ht : w.g+w.widthExtra ≤ w.r := by unfold widthExtra;omega
  have ha := w.horiz
  have hb := w.vert
  have hn := w.height
  unfold loss
  omega

lemma exact_height (h : w.hard) : w.n+w.I+1+w.H = w.δ+w.x := by
  have := w.height
  unfold hard benefit at h
  omega

lemma high_power (h : w.hard) :
    2*(w.i+w.j)+w.m+w.v+2*aliases w.g w.n w.n w.r w.i w.j+w.loss+
      (w.k-w.s)+2+w.weight ≤ 2*(w.g+w.n)+w.cap+4+w.g := by
  have h1 := w.width_loss h
  have h2 := w.width_sum
  have h3 := w.balance
  have h4 := w.depth
  have h5 := w.exact_height h
  have h6 : w.x ≤ (w.x-w.H)+w.H := by omega
  unfold base benefit at h3
  rw [show w.k-w.s = w.p by omega]
  linarith only [h1,h2,h3,h5,h6]

lemma margin (_h : w.hard) : w.weight+w.g ≤ w.cap := by
  have := w.horiz
  have := w.vert
  have := w.depth
  have := w.gr
  have := w.key
  have := w.left
  have := w.right
  unfold weight cap
  omega

def target := w.cap+4+w.g-w.weight

lemma enough_high (h : w.hard) :
    enough w.i w.j w.k w.s w.n w.m w.v w.g w.r w.target := by
  have := w.high_power h
  unfold loss at this
  unfold target enough
  omega


lemma lengths : w.g ≤ w.H ∧ w.r ≤ w.H := by
  have := w.setup.size
  have := w.key
  have := w.gr
  omega

lemma top_gain (h : w.p ≤ w.δ+w.M) :
    w.δ+2*w.x ≤ 2*w.top+w.benefit+w.p+w.M+2*w.H+6 := by
  have := w.setup.spread
  have := w.left
  have := w.right
  have := w.full
  have := w.height
  have := w.lengths
  unfold top benefit
  omega

lemma mid_gain (h : w.δ+w.M ≤ w.p) :
    w.δ+2*w.x ≤ w.mid+w.benefit+w.r+w.p+w.M+2*w.H+1 := by
  have := w.setup.spread
  have := w.left
  have := w.horiz
  have := w.full
  have := w.height
  have := w.lengths
  unfold mid benefit
  omega

lemma center_power :
    w.weight+2*(w.i+w.j-w.top+w.r)+(w.m+w.r)+(w.v+w.r) ≤ w.cap+5 ∨
    w.weight+(w.i+w.j)+(w.i+w.j+(w.m-w.mid)+w.r)+(w.v+w.r)+w.r ≤ w.cap := by
  have hl : w.top ≤ w.i := min_le_of_left_le (min_le_left ..)
  have hm : w.mid ≤ w.m := min_le_of_left_le (min_le_right ..)
  have h := w.balance
  unfold base at h
  rcases le_total w.p (w.δ+w.M) with h1|h1
  · left
    have := w.top_gain h1
    omega
  right
  have := w.mid_gain h1
  omega

end Data

end DswBreach.Switch.Ledger
end
end

/- CostFactors -/
section
noncomputable section
namespace DswBreach.Switch.Ledger
open Roof.Block Reciprocal

open Central Central.Atlas

namespace Data
variable (w : Data) {q K : ℝ} {N : ℕ}

def Fits (N : ℕ) := w.g+max w.n w.l ≤ N ∧ w.i ≤ N

def factor₀ (K N : ℝ) := K*(N+1)+1
def factor₁ (K N : ℝ) := ((N+2)*((N+1)*factor₀ K N))^2*K*K
def factor₂ (K N : ℝ) := (N+2)*(K^3+K^3)*(N+2)*factor₀ K N*K
def factor₃ (K N : ℝ) := (N+1)*((N+1)*((N+1)*4*(N+1)*K^10))
def factor₄ (K N : ℝ) := 2*(factor₃ K N+(factor₁ K N+factor₂ K N))+(K+K^3)^2

lemma price_le (h : w.Fits N) (hq : 1 ≤ q) (hK : 0 ≤ K) :
    price₀ K q w.r w.g (max w.n w.l) ≤ factor₀ K N*q^w.r := by
  have h0 : 0 ≤ q := by linarith
  have hm : ((w.g+max w.n w.l:ℕ):ℝ) ≤ N := Nat.cast_le.mpr h.1
  unfold price₀ factor₀
  rw [add_mul,one_mul,mul_right_comm K ((N:ℝ)+1)]
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add_left hm 1) (by positivity)) (one_le_pow₀ hq)

lemma bill_le (h : w.Fits N) (hq : 1 ≤ q) (hK : 0 ≤ K) :
    Central.bill q K w.i w.j w.n w.l w.top w.r w.g ≤
      ((N:ℝ)+2)*((N+1)*factor₀ K N)*q^(w.i+w.j-w.top+w.r) := by
  have h0 : 0 ≤ q := by linarith
  have hn : (w.n:ℝ) ≤ N := Nat.cast_le.mpr (by have := h.1;omega)
  have hi : (w.i:ℝ) ≤ N := Nat.cast_le.mpr h.2
  have hp := w.price_le h hq hK
  unfold Central.bill
  apply le_trans (b := ((N:ℝ)+2)*(((N:ℝ)+1)*q^(w.i+w.j-w.top)*(factor₀ K N*q^w.r)))
  · apply mul_le_mul (by linarith) _ (by unfold price₀;positivity) (by positivity)
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      hp (by unfold price₀;positivity) (by positivity)
  rw [pow_add _ (w.i+w.j-w.top)]
  exact le_of_eq (by ring)

def centerDeg := 2*(w.i+w.j-w.top+w.r)+(w.m+w.r)+(w.v+w.r)
def meanDeg := (w.i+w.j)+(w.i+w.j+(w.m-w.mid)+w.r)+(w.v+w.r)+w.r

lemma center_le (h : w.Fits N) (hq : 1 ≤ q) (hK : 0 ≤ K) :
    centerTax q K w.i w.j w.n w.l w.top w.r w.g w.m w.v ≤
      factor₁ K N*q^w.centerDeg := by
  have h0 : 0 ≤ q := by linarith
  unfold centerTax
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by unfold Central.bill price₀;positivity) (w.bill_le h hq hK) 2)
    (by positivity)) (by positivity))
  unfold factor₁ centerDeg
  simp only [two_mul,pow_add]
  exact le_of_eq (by ring)

lemma mean_le (h : w.Fits N) (hq : 1 ≤ q) (hK : 0 ≤ K) :
    meanTax K q w.n w.l w.r w.g w.i w.j w.m w.v w.mid ≤
      factor₂ K N*q^w.meanDeg := by
  have h0 : 0 ≤ q := by linarith
  have hn : (w.n:ℝ) ≤ N := Nat.cast_le.mpr (by have := h.1;omega)
  have hp := w.price_le h hq hK
  have hp' : 0 ≤ price₀ K q w.r w.g (max w.n w.l) := by unfold price₀;positivity
  unfold meanTax flatCharge meanCost
  apply le_trans (b := ((N:ℝ)+2)*(q^(w.i+w.j)*(K^3+K^3)) *
    (((N:ℝ)+2)*(q^(w.i+w.j+(w.m-w.mid))*(factor₀ K N*q^w.r)))*(K*q^(w.v+w.r))*q^w.r)
  · have := hp'.trans hp
    gcongr
  unfold factor₂ meanDeg
  simp only [pow_add]
  exact le_of_eq (by ring)


lemma high_le (h : w.Fits N) (hq : 1 ≤ q) (_hK : 0 ≤ K) :
    highCost q K w.i w.n w.target ≤ factor₃ K N*q^w.target := by
  have h0 : 0 ≤ q := by linarith
  have hn : (w.n:ℝ) ≤ N := Nat.cast_le.mpr (by have := h.1;omega)
  have hi : (w.i:ℝ) ≤ N := Nat.cast_le.mpr h.2
  unfold highCost layerCost factor₃
  simp only [mul_assoc]
  gcongr

lemma scale_up {x e a : ℝ} {d b : ℕ} (hq : 1 ≤ q) (hx : x ≤ a*q^d) (ha : 0 ≤ a)
    (he : a ≤ e) (hd : w.weight+d ≤ b) :
    q^w.weight*x ≤ e*q^b := by
  have h0 : 0 ≤ q := by linarith
  apply le_trans (mul_le_mul_of_nonneg_left hx (by positivity))
  rw [mul_left_comm,← pow_add]
  have := ha.trans he
  gcongr

lemma centers (h : w.Fits N) (hq : 1 ≤ q) (hK : 0 ≤ K) :
    q^w.weight*min (centerTax q K w.i w.j w.n w.l w.top w.r w.g w.m w.v)
      (meanTax K q w.n w.l w.r w.g w.i w.j w.m w.v w.mid) ≤
      (factor₁ K N+factor₂ K N)*q^(w.cap+5) := by
  have h1 : 0 ≤ factor₁ K N := by unfold factor₁ factor₀;positivity
  have h2 : 0 ≤ factor₂ K N := by unfold factor₂ factor₀;positivity
  rcases w.center_power with hh|hh
  · exact w.scale_up hq (min_le_of_left_le (w.center_le h hq hK)) h1
      (le_add_of_nonneg_right h2) (by unfold centerDeg;omega)
  exact w.scale_up hq (min_le_of_right_le (w.mean_le h hq hK)) h2
    (le_add_of_nonneg_left h1) (by unfold meanDeg;omega)

end Data

end DswBreach.Switch.Ledger
end
end

/- CostLedger -/
section
noncomputable section
namespace DswBreach.Switch.Ledger
open Roof.Block Reciprocal

open Central Central.Atlas

namespace Data
variable (w : Data) {q K : ℝ} {N : ℕ}

def expense := w.k+w.s+3*w.I+w.B+w.C

lemma high_cost (h : w.Fits N) (hh : w.hard) (hq : 1 ≤ q) (hK : 0 ≤ K)
    {s a : ℝ} (hs : 0 ≤ s) (ha : s*q^w.g ≤ a) :
    q^w.weight*(s*highCost q K w.i w.n w.target) ≤
      a * (factor₃ K N*q^(w.cap+5)) := by
  have h0 : 0 ≤ q := by linarith
  have hn : w.weight+w.target ≤ w.cap+5+w.g := by
    have := w.margin hh
    unfold target
    omega
  have hf : 0 ≤ factor₃ K N := by unfold factor₃;positivity
  rw [mul_left_comm]
  apply le_trans (mul_le_mul_of_nonneg_left (w.scale_up hq
    (w.high_le h hq hK) hf le_rfl hn) hs)
  rw [pow_add _ (w.cap+5),← mul_assoc (factor₃ ..),← mul_assoc,mul_right_comm]
  exact mul_le_mul_of_nonneg_right ha (by positivity)

lemma join {X Y s A B C : ℝ} (ha : 1 ≤ s) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hx : X ≤ s*A) (hy : Y ≤ B) :
    2*(X+Y) ≤ s*(2*(A+B)+C) := by
  have := hy.trans (le_mul_of_one_le_left hB ha)
  nlinarith only [hx,this,mul_nonneg ((by norm_num : (0:ℝ) ≤ 1).trans ha) hC]

lemma sharp_cost (h : w.Fits N) (hh : w.hard) (hq : 1 ≤ q) (hK : 0 ≤ K)
    {s a : ℝ} (hs : 0 ≤ s) (ha : s*q^w.g ≤ a) (ha' : 1 ≤ a) :
    q^w.expense * sharpCost q K s w.i w.j w.n w.l w.top w.mid w.target w.r w.g w.m w.v w.H ≤
      a * (factor₄ K N*q^(w.cap+5)) := by
  have h0 : 0 ≤ q := by linarith
  have hu := w.high_cost h hh hq hK hs ha
  have hv := w.centers h hq hK
  have hw : q^w.weight = q^w.expense * (q^(w.H+w.H))^2 := by
    rw [← pow_mul,← pow_add]
    congr 1
    unfold weight expense
    omega
  rw [hw] at hu hv
  have he := join ha' (by unfold factor₁ factor₂ factor₀;positivity :
    0 ≤ (factor₁ K N+factor₂ K N)*q^(w.cap+5))
    (by positivity : 0 ≤ (K+K^3)^2*q^(w.cap+5)) hu hv
  unfold factor₄ sharpCost
  convert he using 1 <;> ring

lemma plain_cost (h : ¬ w.hard) (hq : 1 ≤ q) (hK : 0 ≤ K) {a : ℝ} (ha : 1 ≤ a) :
    q^w.expense * plain q K w.i w.j w.m w.v w.r w.H ≤
      a * (factor₄ K N*q^(w.cap+5)) := by
  have h0 : 0 ≤ q := by linarith
  have he : w.expense+(w.r+w.r+w.m+w.v)+2*(w.i+w.j+w.H+w.H) ≤ w.cap+5 := by
    have := w.easy h
    unfold expense
    unfold base weight at this
    omega
  apply le_trans (b := (K+K^3)^2*q^(w.expense+(w.r+w.r+w.m+w.v)+2*(w.i+w.j+w.H+w.H)))
  · unfold plain
    simp only [two_mul,pow_add]
    exact le_of_eq (by ring)
  apply le_trans _ (le_mul_of_one_le_left (by
    unfold factor₄ factor₃ factor₁ factor₂ factor₀;positivity) ha)
  have hp : (K+K^3)^2 ≤ factor₄ K N :=
    le_add_of_nonneg_left (by unfold factor₃ factor₁ factor₂ factor₀;positivity)
  exact mul_le_mul hp (pow_le_pow_right₀ hq he) (by positivity) ((sq_nonneg ..).trans hp)

end Data

end DswBreach.Switch.Ledger
end
end

/- WeightedCut -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Switch
open DswBreach.Cells DswBreach.Flags DswBreach.DualRows
open OddTwin OddTwin.Char3ReflectionEngine
variable {F : Type} [Field F] {P S E B I C D J a b x y : F[X]} {L : Form F[X]}
variable {i j k d z H r n : ℕ}

open FruitG1.LeftGram FruitG1.Cusp FruitG1.Selberg FruitG1.Dispersion
variable {s : Fin k → F} {μ ν G A R Y : F[X]} {l m : ℕ}

variable [Fintype F] {T : Finset F[X]} {g : Mat F[X]} {K : ℕ}

variable {w : Cut F} {h : Split L a b w} {U Z f : F[X]}


namespace Central
open FruitG1.Collapse Reciprocal Roof
variable {N : ℕ} {p : F[X]}

namespace Atlas
variable {t : Fin k → F} (p : Atlas h D s t d) {u v : F[X]} {η : ℕ}

open Block Spectrum
variable {ζ δ c τ : ℕ} {ψ : AddChar F ℂ}

open Ledger Ledger.Data
variable {o : Data}

lemma share_le (h : Split L a b w) (hg : G.Monic) :
    share G h.adj.N.S * (Fintype.card F:ℝ)^G.natDegree ≤ scale G L.S 0 := by
  rw [share_cost]
  have h1 : h.adj.N.S ∣ L.S := ⟨h.U,h.adj.base.trans (mul_comm ..)⟩
  have h2 : common G h.adj.N.S 0 ∣ common G L.S 0 := by
    obtain ⟨ha,hb,hc⟩ := dvd_common.mp (dvd_refl (common G h.adj.N.S 0))
    exact dvd_common.mpr ⟨ha,hb.trans h1,hc⟩
  exact pow_le_pow_right₀ (Nat.one_le_cast.mpr Fintype.card_pos)
    (natDegree_le_of_dvd h2 (common_monic hg _ _).ne_zero)

structure Match (o : Data) (G D : F[X]) (k : ℕ) (L : Form F[X]) : Prop where
  depth : o.k = k
  coeff : o.s = L.S.natDegree
  size : o.r = D.natDegree
  lower : o.g = G.natDegree

omit [Fintype F] in
lemma high_condition (hc : o.hard) (hm : Match o G D k L) :
    enough o.i o.j k L.S.natDegree o.n o.m o.v G.natDegree D.natDegree o.target := by
  rw [← hm.depth,← hm.coeff,← hm.size,← hm.lower]
  exact o.enough_high hc

variable {p}

lemma energy_bound (a₀ : p.WeakSize G (o.H+o.δ) o.δ o.H ζ o.l o.i o.j o.m o.v o.n)
    (ae : o.hard → ∀ μ ν, k+d+d = ζ+o.n+(p.block μ ν).divisor.natDegree)
    (hd : D.Monic) (hs : shapeAt L s t) (hg : G.Monic)
    (hψ : ψ ≠ 1) (hk : p.Window G N K o.m o.v o.n o.l)
    (hn : ζ+o.n ≤ N) (hi : o.i ≤ N) (hm : Match o G D k L) :
    (Fintype.card F:ℝ)^o.expense *
      (∑ μ : V F D.natDegree, ∑ ν : V F D.natDegree, ∑ u ∈ nz F o.m, ∑ v ∈ nz F o.v,
        (p.gap G (o.H+o.δ) o.δ o.H u.val v.val μ.val ν.val)^2) ≤
      scale G L.S 0 * (factor₄ K N*(Fintype.card F:ℝ)^(o.cap+5)) := by
  have hq : (1:ℝ) ≤ Fintype.card F := Nat.one_le_cast.mpr Fintype.card_pos
  have hs₀ : 1 ≤ scale G L.S 0 := one_le_pow₀ hq
  have hs₁ := share_le h hg
  rw [← hm.lower] at hs₁
  by_cases hc : o.hard
  · have hh : o.Fits N := ⟨by rw [hm.lower];exact hk.full,hi⟩
    apply le_trans (mul_le_mul_of_nonneg_left
      (sharp_moment (a₀.strict (ae hc)) hd hs hg hψ hk (η := o.top) (η' := o.mid)
        (min_le_of_left_le (min_le_left ..)) (min_le_of_left_le (min_le_right ..))
        (min_le_of_right_le (min_le_left ..)) (by
          have h1 := o.depth
          rw [← hm.depth,← hm.coeff]
          unfold top
          omega)
        (min_le_of_left_le (min_le_left ..)) (min_le_of_left_le (min_le_right ..))
        (min_le_of_right_le (min_le_left ..)) (min_le_of_right_le (min_le_right ..))
        (high_condition hc hm)) (by positivity))
    rw [← hm.size,← hm.lower]
    exact o.sharp_cost hh hc hq (by positivity) (share_nonneg ..) hs₁ hs₀
  apply le_trans (mul_le_mul_of_nonneg_left (trivial_sum a₀ hd hs hg hk hn) (by positivity))
  rw [← hm.size]
  exact o.plain_cost hc hq (by positivity) hs₀

end Atlas
end Central
end DswBreach.Switch
end
end

/- Dimensions -/
section
noncomputable section
namespace DswBreach.Switch.Ledger
open Roof.Block Reciprocal


structure Region (H δ x M k s r g I B C U : ℕ) : Prop where
  setup : Layout H δ (x-H) M
  xpos : 1 ≤ x
  key : k+2*r+1 = x
  depth : s ≤ k
  cut : U ≤ s
  div : g ≤ r
  left : I+B ≤ δ
  right : I+C ≤ δ
  full : g+I+B+C+U ≤ H+δ

namespace Region
variable {H δ x M k s r g I B C U : ℕ}

def data (a : Region H δ x M k s r g I B C U) : Data where
  H := H
  δ := δ
  x := x
  M := M
  r := r
  p := k-s
  g := g
  k := k
  s := s
  I := I
  B := B
  C := C
  U := U
  i := δ-(I+B)
  j := δ-(I+C)
  l := H+δ-(g+I+B+C+U)
  m := δ+x-(I+C+U+r)
  v := δ+x-(I+B+U+r)
  n := δ+x-(H+I+1)
  setup := a.setup
  gr := a.div
  key := a.key
  depth := Nat.sub_add_cancel a.depth
  left := by have := a.left;omega
  right := by have := a.right;omega
  full := by have := a.full;omega
  horiz := (by have := a.right;have := a.cut;have := a.key;have := a.depth;omega)
  vert := (by have := a.left;have := a.cut;have := a.key;have := a.depth;omega)
  height := rfl
  cut := a.cut

end Region

namespace Data
variable (o : Data)

lemma ample : min o.i o.j ≤ min o.m o.v := by
  have := o.key
  have := o.depth
  have := o.cut
  have := o.horiz
  have := o.vert
  have := o.left
  have := o.right
  omega

def level := o.δ+o.x-o.r
def word := o.δ+o.r+o.k
def rest := o.g+o.l

lemma level_eq : o.level = o.word+1 := by
  have := o.key
  unfold level word
  omega

lemma first : o.m+(o.I+o.U+o.C) = o.level := by
  unfold level
  have := o.horiz
  omega

lemma last : o.v+(o.I+o.U+o.B) = o.level := by
  unfold level
  have := o.vert
  omega

lemma ceiling :
    o.k+o.word+o.word ≤ o.rest+o.n+(o.k+o.k+(o.I+(o.B+o.I+(o.U+o.C)))) := by
  have := o.key
  have := o.full
  have := o.height
  unfold rest word
  omega

lemma ceiling_exact (h : o.hard ∨ o.n ≠ 0) :
    o.k+o.word+o.word = o.rest+o.n+(o.k+o.k+(o.I+(o.B+o.I+(o.U+o.C)))) := by
  have := o.key
  have := o.full
  have := o.height
  unfold rest word
  have : o.n+o.I+1+o.H = o.δ+o.x := h.elim o.exact_height (fun _ => by omega)
  omega

def bound (k z x : ℕ) := 4*(k+z+x+1)

lemma max_degree : o.rest+o.n ≤ bound o.k (o.H+o.δ) o.x ∧
    o.g+max o.n o.l ≤ bound o.k (o.H+o.δ) o.x ∧
    o.k+2*o.r+o.m+o.v ≤ bound o.k (o.H+o.δ) o.x := by
  have := o.key
  have := o.full
  have := o.height
  have := o.horiz
  have := o.vert
  unfold bound rest
  omega
end Data

end DswBreach.Switch.Ledger
end
end

/- Linked -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Switch
open DswBreach.Cells DswBreach.Flags DswBreach.DualRows
open OddTwin OddTwin.Char3ReflectionEngine
variable {F : Type} [Field F] {P S E B I C D J a b x y : F[X]} {L : Form F[X]}
variable {i j k d z H r n : ℕ}

open FruitG1.LeftGram FruitG1.Cusp FruitG1.Selberg FruitG1.Dispersion
variable {s : Fin k → F} {μ ν G A R Y : F[X]} {l m : ℕ}

variable [Fintype F] {T : Finset F[X]} {g : Mat F[X]} {K : ℕ}

variable {w : Cut F} {h : Split L a b w} {U Z f : F[X]}


namespace Central
open FruitG1.Collapse Reciprocal Roof
variable {N : ℕ} {p : F[X]}

namespace Atlas
variable {t : Fin k → F} (p : Atlas h D s t d) {u v : F[X]} {η : ℕ}

open Block Spectrum
variable {ζ δ c τ : ℕ} {ψ : AddChar F ℂ}

open Ledger Ledger.Data
variable {o : Data}

structure Linked (o : Data) (h : Split L a b w) (G D : F[X]) (k d : ℕ)
    : Prop extends Match o G D k L where
  I : o.I = w.2.1.natDegree
  B : o.B = w.1.natDegree
  C : o.C = h.C.natDegree
  U : o.U = h.U.natDegree
  word : o.word = d

namespace Linked
variable (hc : Linked o h G D k d)

include hc
omit [Fintype F] in
lemma factor_degree : (factor w).natDegree = o.B+o.I+(o.U+o.C) := by
  rw [factor,h.cw,(h.bm.mul h.im).natDegree_mul (h.um.mul h.cm),
    h.bm.natDegree_mul h.im,h.um.natDegree_mul h.cm,hc.I,hc.B,hc.C,hc.U]

omit [Fintype F] in
lemma left_degree : h.left.natDegree = o.I+o.B := by
  rw [Split.left,h.im.natDegree_mul h.bm,hc.I,hc.B]

omit [Fintype F] in
lemma right_degree : h.right.natDegree = o.I+o.C := by
  rw [Split.right,h.im.natDegree_mul h.cm,hc.I,hc.C]

omit [Fintype F] in
lemma hor_degree : (horizontal h).natDegree = o.I+o.U+o.C := by
  rw [horizontal,(h.im.mul h.um).natDegree_mul h.cm,h.im.natDegree_mul h.um,hc.I,hc.U,hc.C]

omit [Fintype F] in
lemma ver_degree : (vertical h).natDegree = o.I+o.U+o.B := by
  rw [vertical,(h.im.mul h.um).natDegree_mul h.bm,h.im.natDegree_mul h.um,hc.I,hc.U,hc.B]

lemma layout (p : Atlas h D s t d) (hd : D.Monic) (μ ν : F[X]) :
    WeakLayout (p.block μ ν) o.i o.j o.rest o.n := by
  constructor
  · rw [leadL_degree _ hd,hc.left_degree,← hc.depth,← hc.size,← hc.word,Data.word]
    have := o.left
    omega
  · rw [leadR_degree _ hd,hc.right_degree,← hc.depth,← hc.size,← hc.word,Data.word]
    have := o.right
    omega
  rw [divisor_degree,hc.factor_degree,← hc.depth,← hc.I,← hc.word]
  exact o.ceiling

lemma exact_at (p : Atlas h D s t d) (he : o.hard ∨ o.n ≠ 0) (μ ν : F[X]) :
    k+d+d = o.rest+o.n+(p.block μ ν).divisor.natDegree := by
  rw [divisor_degree,hc.factor_degree,← hc.depth,← hc.I,← hc.word]
  exact o.ceiling_exact he

lemma size_at (p : Atlas h D s t d) (hd : D.Monic) (hg : G.Monic) :
    p.WeakSize G (o.H+o.δ) o.δ o.H o.rest o.l o.i o.j o.m o.v o.n where
  block_eq := hc.layout p hd
  origin := by
    rw [hg.natDegree_mul h.factor_monic,hc.factor_degree,← hc.lower]
    have := o.full
    omega
  norm := by
    rw [hc.factor_degree,Data.rest]
    have := o.full
    omega
  level := Nat.add_comm ..
  left := by rw [hc.left_degree,← add_assoc,o.left]
  right := by rw [hc.right_degree,← add_assoc,o.right]
  um := by rw [hc.hor_degree,o.first,o.level_eq,hc.word]
  vm := by rw [hc.ver_degree,o.last,o.level_eq,hc.word]
  ample := o.ample

end Linked

end Atlas
end Central
end DswBreach.Switch
end
end

/- LinkedEnergy -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Switch
open DswBreach.Cells DswBreach.Flags DswBreach.DualRows
open OddTwin OddTwin.Char3ReflectionEngine
variable {F : Type} [Field F] {P S E B I C D J a b x y : F[X]} {L : Form F[X]}
variable {i j k d z H r n : ℕ}

open FruitG1.LeftGram FruitG1.Cusp FruitG1.Selberg FruitG1.Dispersion
variable {s : Fin k → F} {μ ν G A R Y : F[X]} {l m : ℕ}

variable [Fintype F] {T : Finset F[X]} {g : Mat F[X]} {K : ℕ}

variable {w : Cut F} {h : Split L a b w} {U Z f : F[X]}


namespace Central
open FruitG1.Collapse Reciprocal Roof
variable {N : ℕ} {p : F[X]}

namespace Atlas
variable {t : Fin k → F} (p : Atlas h D s t d) {u v : F[X]} {η : ℕ}

open Block Spectrum
variable {ζ δ c τ : ℕ} {ψ : AddChar F ℂ}

open Ledger Ledger.Data
variable {o : Data}

namespace Linked
variable (hc : Linked o h G D k d)

include hc
lemma window_at (p : Atlas h D s t d) (hs : L.S ≠ 0) (hd : D.Monic)
    (ht : Data.bound k (o.H+o.δ) o.x ≤ N) (hk : lossAt F N K) :
    p.Window G N K o.m o.v o.n o.l := by
  have ha := o.max_degree
  have hk₀ : o.k = k := hc.depth
  have hr : o.r = D.natDegree := hc.size
  have hg : o.g = G.natDegree := hc.lower
  have hl : o.s = L.S.natDegree := hc.coeff
  have hd₀ := o.depth
  have h1 : h.adj.N.S.natDegree ≤ o.s := by
    rw [hl]
    exact natDegree_le_of_dvd ⟨h.U,h.adj.base.trans (mul_comm ..)⟩ hs
  rw [← hk₀] at ht
  refine ⟨⟨hk,by omega,by omega,?_,?_⟩,?_,by omega⟩
  · exact natDegree_mul_le.trans (by omega)
  · intro u hu v hv
    have hu₀ := (mem_filter.mp hu).2
    have hv₀ := (mem_filter.mp hv).2
    have hu₁ := (mem_lt_iff hu₀).mp u.property
    have hv₁ := (mem_lt_iff hv₀).mp v.property
    apply hk _ (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hd.ne_zero)) hu₀) hv₀)
    have h2 : (-D^2*u.val).natDegree ≤ (-D^2).natDegree + u.val.natDegree := natDegree_mul_le
    rw [natDegree_neg,natDegree_pow] at h2
    exact natDegree_mul_le.trans (by omega)
  apply natDegree_mul_le.trans
  rw [natDegree_neg,natDegree_pow]
  omega

theorem linked_energy (p : Atlas h D s t d) (hs : shapeAt L s t) (hd : D.Monic) (hg : G.Monic)
    (hψ : ψ ≠ 1) (ht : Data.bound k (o.H+o.δ) o.x ≤ N) (hk : lossAt F N K) :
    (Fintype.card F:ℝ)^o.expense *
      (∑ μ : V F D.natDegree, ∑ ν : V F D.natDegree, ∑ u ∈ nz F o.m, ∑ v ∈ nz F o.v,
        (p.gap G (o.H+o.δ) o.δ o.H u.val v.val μ.val ν.val)^2) ≤
      scale G L.S 0 * (factor₄ K N*(Fintype.card F:ℝ)^(o.cap+5)) := by
  have hh := o.max_degree
  rw [← hc.depth] at ht
  have he := o.left
  have h1 := hc.window_at p hs.1 hd (by rwa [← hc.depth]) hk
  exact energy_bound (hc.size_at p hd hg) (fun h => hc.exact_at p (.inl h)) hd hs hg hψ h1 (by omega)
    (by unfold Data.bound at ht;omega) hc.toMatch

end Linked

end Atlas
end Central
end DswBreach.Switch
end
end

/- ActiveCut -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Switch
open DswBreach.Cells DswBreach.Flags DswBreach.DualRows
open OddTwin OddTwin.Char3ReflectionEngine
variable {F : Type} [Field F] {P S E B I C D J a b x y : F[X]} {L : Form F[X]}
variable {i j k d z H r n : ℕ}

open FruitG1.LeftGram FruitG1.Cusp FruitG1.Selberg FruitG1.Dispersion
variable {s : Fin k → F} {μ ν G A R Y : F[X]} {l m : ℕ}

variable [Fintype F] {T : Finset F[X]} {g : Mat F[X]} {K : ℕ}

variable {w : Cut F} {h : Split L a b w} {U Z f : F[X]}


namespace Central
open FruitG1.Collapse Reciprocal Roof
variable {N : ℕ} {p : F[X]}

namespace Atlas
variable {t : Fin k → F} (p : Atlas h D s t d) {u v : F[X]} {η : ℕ}

open Block Spectrum
variable {ζ δ c τ : ℕ} {ψ : AddChar F ℂ}

open Ledger Ledger.Data
variable {o : Data}

variable {a₁ b₁ : F[X]}

omit [Fintype F] in
lemma live_support (h : Split L a b w) (ha : Live L a₁ b₁ w) :
    horizontal h ∣ a₁ ∧ vertical h ∣ b₁ := by
  obtain ⟨x,y,hbs,hx,hy,hb',_,_,hiy⟩ := ha
  have hsu : h.U ∣ L.S := ⟨_,h.adj.base⟩
  rw [h.cw] at hx hy
  rw [← mul_assoc] at hx
  exact ⟨hx,L.second_factor hsu hiy hb' hy
    (hbs.of_isCoprime_of_dvd_right hsu) h.im.ne_zero⟩

lemma not_active (h' : ¬ Live L a b w) (D G A R : F[X]) (z δ H : ℕ) :
    difference D z δ H L a b A R w G = 0 := by
  have he (x y) : ¬ accepts L a b x y w := fun hx => h' ⟨x,y,hx⟩
  simp [difference,partSum,localTest,he]

def grow (hp : P.Monic) (hm : m+P.natDegree = n) (u : V F m) : V F n :=
  ⟨P*u.val,LT_mono hm.le ((mul_lt_iff hp.ne_zero _ _).mpr u.property)⟩

omit [Fintype F] in
lemma grow_inj (hp : P.Monic) (hm : m+P.natDegree = n) : Function.Injective (grow hp hm) :=
  fun _ _ h => Subtype.ext (mul_left_cancel₀ hp.ne_zero (congrArg Subtype.val h))

lemma grow_sum (hp : P.Monic) (hm : m+P.natDegree = n) (f : F[X] → ℝ)
    (hf : ∀ u ∈ nz F n, ¬ P ∣ u.val → f u.val = 0) :
    (∑ u ∈ nz F n, f u.val) = ∑ u ∈ nz F m, f (P*u.val) := by
  have h1 : (nz F m).image (grow hp hm) ⊆ nz F n := by
    intro u hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    exact mem_filter.mpr ⟨mem_univ _,mul_ne_zero hp.ne_zero (mem_filter.mp hx).2⟩
  have h2 (u) (hu : u ∈ nz F n) (hn : u ∉ (nz F m).image (grow hp hm)) : f u.val = 0 := by
    apply hf u hu
    rintro ⟨v,hv⟩
    have he : P*v ∈ V F (m+P.natDegree) := by rw [hm,← hv];exact u.property
    let w : V F m := ⟨v,(mul_lt_iff hp.ne_zero _ _).mp he⟩
    have hw : w.val ≠ 0 := by
      intro h0
      apply (mem_filter.mp hu).2
      change v = 0 at h0
      rw [hv,h0,mul_zero]
    exact hn (mem_image.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,hw⟩,Subtype.ext hv.symm⟩)
  rw [← sum_subset h1 h2,sum_image (grow_inj hp hm).injOn]
  rfl

def fieldGap (L : Form F[X]) (w : Cut F) (G D : F[X]) (s t : Fin k → F)
    (z δ H d : ℕ) (μ ν a b : F[X]) :=
  difference D z δ H L a b (center D a μ s d) (center D b ν t d) w G

lemma grow_pair (hc : Linked o h G D k d) (p : Atlas h D s t d) (μ ν : F[X]) :
    (∑ u ∈ nz F o.level, ∑ v ∈ nz F o.level,
      (fieldGap L w G D s t (o.H+o.δ) o.δ o.H d μ ν u.val v.val)^2) =
      ∑ u ∈ nz F o.m, ∑ v ∈ nz F o.v,
        (p.gap G (o.H+o.δ) o.δ o.H u.val v.val μ ν)^2 := by
  let f a b := (fieldGap L w G D s t (o.H+o.δ) o.δ o.H d μ ν a b)^2
  have hu : o.m+(horizontal h).natDegree = o.level := by rw [hc.hor_degree,o.first]
  have hv : o.v+(vertical h).natDegree = o.level := by rw [hc.ver_degree,o.last]
  have h0 (x y) (hh : ¬ Live L x y w) : f x y = 0 := by
    unfold f fieldGap
    rw [not_active hh]
    norm_num
  apply Eq.trans (grow_sum (horizontal_monic h) hu (fun u => ∑ v ∈ nz F o.level, f u v.val)
    (fun u _ hu₀ => sum_eq_zero fun v _ => h0 u.val v.val (fun he => hu₀ (live_support h he).1)))
  refine sum_congr rfl fun u _ => ?_
  exact grow_sum (vertical_monic h) hv (f (horizontal h*u.val)) (fun v _ hv₀ =>
    h0 _ _ (fun he => hv₀ (live_support h he).2))

end Atlas
end Central
end DswBreach.Switch
end
end

/- BlockSum -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Switch
open DswBreach.Cells DswBreach.Flags DswBreach.DualRows
open OddTwin OddTwin.Char3ReflectionEngine
variable {F : Type} [Field F] {P S E B I C D J a b x y : F[X]} {L : Form F[X]}
variable {i j k d z H r n : ℕ}

open FruitG1.LeftGram FruitG1.Cusp FruitG1.Selberg FruitG1.Dispersion
variable {s : Fin k → F} {μ ν G A R Y : F[X]} {l m : ℕ}

variable [Fintype F] {T : Finset F[X]} {g : Mat F[X]} {K : ℕ}

variable {w : Cut F} {h : Split L a b w} {U Z f : F[X]}


namespace Central
open FruitG1.Collapse Reciprocal Roof
variable {N : ℕ} {p : F[X]}

open Block Ledger Ledger.Data Atlas DswBreach.Duplicates

namespace Shell
variable {t : Fin k → F} {o : Data} {δ x₀ M₀ : ℕ} {ψ : AddChar F ℂ}


def energy (L : Form F[X]) (w : Cut F) (G D : F[X]) (s t : Fin k → F)
    (H δ _x : ℕ) :=
  let d := δ+D.natDegree+k
  (Fintype.card F:ℝ)^(2*w.2.1.natDegree) *
    ∑ μ : V F D.natDegree, ∑ ν : V F D.natDegree, ∑ u ∈ nz F (d+1), ∑ v ∈ nz F (d+1),
      (fieldGap L w G D s t (H+δ) δ H d μ.val ν.val u.val v.val)^2

lemma energy_nonneg (L : Form F[X]) (w : Cut F) (G D : F[X]) (s t : Fin k → F)
    (H δ x : ℕ) : 0 ≤ energy L w G D s t H δ x := by unfold energy;dsimp;positivity

def limit (q K N : ℝ) (H δ x M k : ℕ) :=
  factor₄ K N*q^(4*(H+δ)+k+2*H+(δ+x)+M+5)

def due (F : Type) [Field F] [Fintype F] (G S : F[X]) (K N H δ x M k : ℕ) :=
  scale G S 0 * limit (Fintype.card F) K N H δ x M k

lemma due_pos (G S : F[X]) (K N H δ x M k : ℕ) : 0 ≤ due F G S K N H δ x M k := by
  unfold due limit factor₄ factor₃ factor₂ factor₁ factor₀ scale
  positivity

lemma linked_cost (hc : Linked o h G D k (o.δ+D.natDegree+k)) (hs : shapeAt L s t)
    (hd : D.Monic) (hg : G.Monic) (hψ : ψ ≠ 1) (ht : Data.bound k (o.H+o.δ) o.x ≤ N)
    (hk : lossAt F N K) (hcop : IsCoprime (factor w) D) :
    (Fintype.card F:ℝ)^(k+L.S.natDegree+(o.B+o.I+o.C)) *
        energy L w G D s t o.H o.δ o.x ≤ due F G L.S K N o.H o.δ o.x o.M k := by
  obtain ⟨p⟩ := atlas_exists h hcop s t (o.δ+D.natDegree+k)
  have he : o.level = o.δ+D.natDegree+k+1 := o.level_eq.trans (congrArg (· + 1) hc.word)
  have hh := hc.linked_energy p hs hd hg hψ ht hk
  unfold energy
  dsimp only
  rw [← he,← mul_assoc,← pow_add]
  have hw : k+L.S.natDegree+(o.B+o.I+o.C)+2*w.2.1.natDegree = o.expense := by
    rw [← hc.depth,← hc.coeff,← hc.I]
    unfold Data.expense
    omega
  rw [hw]
  simp_rw [grow_pair hc p]
  unfold due limit
  have h0 := hc.depth
  conv_rhs => rw [← h0]
  exact hh

omit [Fintype F] in
lemma depth (hs : shapeAt L s t) : L.S.natDegree ≤ k := by
  have h1 := (mem_lt_iff (neg_ne_zero.mpr hs.1)).mp (show -L.S ∈ V F k from hs.2.1)
  rw [natDegree_neg] at h1
  exact h1.le

def small (h : Split L a b w) (δ : ℕ) := h.left.natDegree ≤ δ ∧ h.right.natDegree ≤ δ

omit [Fintype F] in
lemma region (hp : Ledger.Layout H δ (x₀-H) M₀) (hs : shapeAt L s t)
    (hx : 1 ≤ x₀) (he : k+2*D.natDegree+1 = x₀)
    (hd : D.Monic) (hg : G.Monic) (hv : G ∣ D)
    (h : Split L a b w) (hc : small h δ) (hf : (G*factor w).natDegree ≤ H+δ) :
    Ledger.Region H δ x₀ M₀ k L.S.natDegree D.natDegree G.natDegree w.2.1.natDegree
      w.1.natDegree h.C.natDegree h.U.natDegree := by
  obtain ⟨ha,hb⟩ := hc
  rw [Split.left,h.im.natDegree_mul h.bm] at ha
  rw [Split.right,h.im.natDegree_mul h.cm] at hb
  rw [hg.natDegree_mul h.factor_monic,factor,h.cw,(h.bm.mul h.im).natDegree_mul
    (h.um.mul h.cm),h.bm.natDegree_mul h.im,h.um.natDegree_mul h.cm] at hf
  exact ⟨hp,hx,he,depth hs,natDegree_le_of_dvd ⟨_,h.adj.base⟩ hs.1,
    natDegree_le_of_dvd hv hd.ne_zero,ha,hb,by omega⟩


lemma short_cost (hp : Ledger.Layout H δ (x₀-H) M₀) (hs : shapeAt L s t)
    (hx : 1 ≤ x₀) (he : k+2*D.natDegree+1 = x₀)
    (hd : D.Monic) (hg : G.Monic) (hv : G ∣ D) (hψ : ψ ≠ 1)
    (ht : Data.bound k (H+δ) x₀ ≤ N) (hk : lossAt F N K)
    (h : Split L a b w) (hc : small h δ) (hf : (G*factor w).natDegree ≤ H+δ)
    (hcp : IsCoprime (factor w) D) :
    (Fintype.card F:ℝ)^(k+L.S.natDegree+(w.1.natDegree+w.2.1.natDegree+h.C.natDegree)) *
        energy L w G D s t H δ x₀ ≤ due F G L.S K N H δ x₀ M₀ k := by
  let o := (region hp hs hx he hd hg hv h hc hf).data
  have hm : Linked o h G D k (δ+D.natDegree+k) := ⟨⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩
  have ht' : Data.bound k (o.H+o.δ) o.x ≤ N := ht
  have hh := linked_cost (o := o) hm hs hd hg hψ ht' hk hcp
  dsimp only [o,Ledger.Region.data] at hh
  exact hh

end Shell
end Central
end DswBreach.Switch
end
end

/- CutMass -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Switch
open DswBreach.Cells DswBreach.Flags DswBreach.DualRows
open OddTwin OddTwin.Char3ReflectionEngine
variable {F : Type} [Field F] {P S E B I C D J a b x y : F[X]} {L : Form F[X]}
variable {i j k d z H r n : ℕ}

open FruitG1.LeftGram FruitG1.Cusp FruitG1.Selberg FruitG1.Dispersion
variable {s : Fin k → F} {μ ν G A R Y : F[X]} {l m : ℕ}

variable [Fintype F] {T : Finset F[X]} {g : Mat F[X]} {K : ℕ}

variable {w : Cut F} {h : Split L a b w} {U Z f : F[X]}


namespace Central
open FruitG1.Collapse Reciprocal Roof
variable {N : ℕ} {p : F[X]}

open Spectrum Block Ledger Ledger.Data Atlas DswBreach.Duplicates

namespace Shell
variable {t : Fin k → F} {o : Data} {δ x₀ M₀ : ℕ} {ψ : AddChar F ℂ}


def allCuts (F : Type) [Field F] [Fintype F] (n : ℕ) : Finset (Cut F) :=
  (through F n).sigma fun _ => (through F n).sigma fun _ => through F n

def fraction (S : F[X]) (w : Cut F) :=
  (1 / (Fintype.card F:ℝ)^w.1.natDegree) *
    ((1 / (Fintype.card F:ℝ)^w.2.1.natDegree) * share w.2.2 S)

lemma fraction_nonneg (S : F[X]) (w : Cut F) : 0 ≤ fraction S w := by
  unfold fraction share scale
  positivity

lemma slice_share (hk : lossAt F N K) (hs : S ≠ 0) (hn : S.natDegree ≤ N) (j : ℕ) :
    (∑ P ∈ DualRows.slice F j, share P S) ≤ K := by
  rw [DualRows.slice,sum_image Subtype.val_injective.injOn]
  have hh (J : M F j) : share J.val S = scale J.val S 0/(Fintype.card F:ℝ)^j := by
    rw [share,J.property.2]
  simp_rw [hh]
  rw [← sum_div]
  exact (div_le_iff₀ (by positivity)).mpr (scale_average hk hs hn j)

lemma through_share (hk : lossAt F N K) (hs : S ≠ 0) (hn : S.natDegree ≤ N) (n : ℕ) :
    (∑ P ∈ through F n, share P S) ≤ ((n:ℝ)+1)*K := by
  have h : (↑(range (n+1)) : Set ℕ).PairwiseDisjoint (DualRows.slice F) := by
    intro i _ j _ hij
    exact disjoint_left.mpr fun x hi hj =>
      hij ((mem_slice.mp hi).2.symm.trans (mem_slice.mp hj).2)
  rw [through,sum_biUnion h]
  exact (sum_le_card_nsmul _ _ _ (fun j _ => slice_share hk hs hn j)).trans_eq (by simp)

lemma total_mass (hk : lossAt F N K) (hs : S ≠ 0) (hn : S.natDegree ≤ N) (n : ℕ) :
    (∑ w ∈ allCuts F n, fraction S w) ≤ ((n:ℝ)+1)^3*K := by
  simp only [allCuts,sum_sigma,fraction,← mul_sum,← sum_mul,through_mass]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (through_share hk hs hn n) (by positivity)) (by positivity))
  exact le_of_eq (by ring)

lemma subfactor (h : Split L a b w) :
    1 ≤ (Fintype.card F:ℝ)^(w.1.natDegree+w.2.1.natDegree+h.C.natDegree) * fraction L.S w := by
  have hm : w.2.2.Monic := by rw [h.cw];exact h.um.mul h.cm
  have hu : h.U ∣ common w.2.2 L.S 0 :=
    dvd_common.mpr ⟨⟨_,h.cw⟩,⟨_,h.adj.base⟩,dvd_zero _⟩
  have hs : (Fintype.card F:ℝ)^h.U.natDegree ≤ scale w.2.2 L.S 0 :=
    pow_le_pow_right₀ (Nat.one_le_cast.mpr Fintype.card_pos)
      (natDegree_le_of_dvd hu (common_monic hm _ _).ne_zero)
  have hd : w.2.2.natDegree = h.U.natDegree+h.C.natDegree := by
    rw [h.cw,h.um.natDegree_mul h.cm]
  unfold fraction share
  rw [hd]
  simp only [pow_add]
  field_simp
  exact hs

lemma weighted {q A B x : ℝ} {d e : ℕ} (ha : 0 ≤ A) (hx : 0 ≤ x)
    (h : q^(d+e)*A ≤ B) (hp : 1 ≤ q^e*x) (hq : 0 ≤ q) :
    q^d*A ≤ B*x := by
  rw [pow_add] at h
  apply le_trans (le_mul_of_one_le_right (mul_nonneg (by positivity) ha) hp)
  apply le_trans _ (mul_le_mul_of_nonneg_right h hx)
  exact le_of_eq (by ring)

end Shell
end Central
end DswBreach.Switch
end
end

/- ModulusMass -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Switch
open DswBreach.Cells DswBreach.Flags DswBreach.DualRows
open OddTwin OddTwin.Char3ReflectionEngine
variable {F : Type} [Field F] {P S E B I C D J a b x y : F[X]} {L : Form F[X]}
variable {i j k d z H r n : ℕ}

open FruitG1.LeftGram FruitG1.Cusp FruitG1.Selberg FruitG1.Dispersion
variable {s : Fin k → F} {μ ν G A R Y : F[X]} {l m : ℕ}

variable [Fintype F] {T : Finset F[X]} {g : Mat F[X]} {K : ℕ}

variable {w : Cut F} {h : Split L a b w} {U Z f : F[X]}


namespace Central
open FruitG1.Collapse Reciprocal Roof
variable {N : ℕ} {p : F[X]}

open Block Ledger Ledger.Data Atlas DswBreach.Duplicates

namespace Shell
variable {t : Fin k → F} {o : Data} {δ x₀ M₀ : ℕ} {ψ : AddChar F ℂ}


open Spectrum

lemma divisor_index (hd : D ∈ M F r) :
    monicDivisors D = (through F r).filter (fun P => P ∣ D) := by
  ext P
  rw [mem_monicDivisors_iff hd.1.ne_zero,mem_filter,mem_through]
  exact ⟨fun h => ⟨⟨h.1,(natDegree_le_of_dvd h.2 hd.1.ne_zero).trans hd.2.le⟩,h.2⟩,
    fun h => ⟨h.1.1,h.2⟩⟩

lemma divisor_mass (S : F[X]) (r : ℕ) :
    (∑ D : M F r, ∑ G ∈ monicDivisors D.val, scale G S 0) =
      (Fintype.card F:ℝ)^r * ∑ G ∈ through F r, share G S := by
  simp_rw [divisor_index (Subtype.property _),sum_filter]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun G hG => ?_
  obtain ⟨hm,ht⟩ := mem_through.mp hG
  rw [← sum_filter,sum_multiples hm (Nat.add_sub_of_le ht) (fun _ => scale G S 0),
    sum_const,card_univ,card_M,nsmul_eq_mul,Nat.cast_pow,← share_cost G S,
    mul_left_comm,← pow_add,Nat.sub_add_cancel ht,mul_comm]

lemma divisor_average (hk : lossAt F N K) (hs : S ≠ 0) (hn : S.natDegree ≤ N) (r : ℕ) :
    (∑ D : M F r, ∑ G ∈ monicDivisors D.val, scale G S 0) ≤
      (Fintype.card F:ℝ)^r * (((r:ℝ)+1)*K) := by
  rw [divisor_mass]
  exact mul_le_mul_of_nonneg_left (through_share hk hs hn r) (by positivity)

def eligible (L : Form F[X]) (D G : F[X]) (H δ : ℕ) (w : Cut F) :=
  (G*factor w).natDegree ≤ H+δ ∧ IsCoprime (factor w) D ∧
    ∃ a b, ∃ h : Split L a b w, small h δ

def pool (L : Form F[X]) (D G : F[X]) (H δ N : ℕ) :=
  (allCuts F N).filter (eligible L D G H δ)

lemma pool_mass (hk : lossAt F N K) (hs : S ≠ 0) (hn : S.natDegree ≤ N)
    (T : Finset (Cut F)) (ht : T ⊆ allCuts F N)
    (f : Cut F → ℝ) {A : ℝ} (ha : 0 ≤ A) (hf : ∀ w ∈ T,
      f w ≤ A*fraction S w) :
    (∑ w ∈ T, f w) ≤ A*(((N:ℝ)+1)^3*K) := by
  apply le_trans (sum_le_sum hf)
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ ha
  exact (sum_le_sum_of_subset_of_nonneg ht (fun w _ _ => fraction_nonneg S w)).trans
    (total_mass hk hs hn N)

lemma pool_cost (hp : Ledger.Layout H δ (x₀-H) M₀) (hs : shapeAt L s t)
    (hx : 1 ≤ x₀) (he : k+2*D.natDegree+1 = x₀)
    (hd : D.Monic) (hg : G.Monic) (hv : G ∣ D) (hψ : ψ ≠ 1)
    (ht : Data.bound k (H+δ) x₀ ≤ N) (hk : lossAt F N K) :
    (Fintype.card F:ℝ)^(k+L.S.natDegree) *
      (∑ w ∈ pool L D G H δ N, energy L w G D s t H δ x₀) ≤
      due F G L.S K N H δ x₀ M₀ k * (((N:ℝ)+1)^3*K) := by
  have ht' : L.S.natDegree ≤ N := (depth hs).trans (by unfold Data.bound at ht;omega)
  rw [mul_sum]
  refine pool_mass hk hs.1 ht' _ (filter_subset _ _) _ (due_pos ..) ?_
  intro w hw
  obtain ⟨hf,hcp,a,b,h,hc⟩ := (mem_filter.mp hw).2
  exact weighted (energy_nonneg ..) (fraction_nonneg ..)
    (short_cost hp hs hx he hd hg hv hψ ht hk h hc hf hcp) (subfactor h) (by positivity)

end Shell
end Central
end DswBreach.Switch
end
end

/- FrameSum -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Switch
open DswBreach.Cells DswBreach.Flags DswBreach.DualRows
open OddTwin OddTwin.Char3ReflectionEngine
variable {F : Type} [Field F] {P S E B I C D J a b x y : F[X]} {L : Form F[X]}
variable {i j k d z H r n : ℕ}

open FruitG1.LeftGram FruitG1.Cusp FruitG1.Selberg FruitG1.Dispersion
variable {s : Fin k → F} {μ ν G A R Y : F[X]} {l m : ℕ}

variable [Fintype F] {T : Finset F[X]} {g : Mat F[X]} {K : ℕ}

variable {w : Cut F} {h : Split L a b w} {U Z f : F[X]}


namespace Central
open FruitG1.Collapse Reciprocal Roof
variable {N : ℕ} {p : F[X]}

open Block Ledger Ledger.Data Atlas DswBreach.Duplicates

namespace Shell
variable {t : Fin k → F} {o : Data} {δ x₀ M₀ : ℕ} {ψ : AddChar F ℂ}


variable {W : F[X]}
def formAt (p : Frame W k) := asForm p.2.val p.2.property.1

def shell (W : F[X]) (k j : ℕ) := (frameOff W k).filter (fun p => (baseC p).val.natDegree = j)

lemma depth_lt {p : Frame W k} (hp : p ∈ frameOff W k) : (baseC p).val.natDegree < k :=
  (mem_lt_iff (mem_filter.mp hp).2).mp (baseC p).property

lemma shell_size (W : F[X]) (k j : ℕ) :
    (shell W k j).card ≤ Fintype.card F^(k+j+1) := by
  let f (p : Frame W k) : V F (j+1) :=
    if hp : p ∈ shell W k j then ⟨(baseC p).val,(mem_lt_iff
      (mem_filter.mp (mem_filter.mp hp).1).2).mpr (by have := (mem_filter.mp hp).2;omega)⟩ else 0
  have hv (p) (hp : p ∈ shell W k j) : (f p).val = (baseC p).val := by simp [f,hp]
  have hh : Fintype.card ((Fin k → F) × V F (j+1)) = Fintype.card F^(k+j+1) := by
    rw [Fintype.card_prod,card_V,Fintype.card_fun,Fintype.card_fin,← pow_add,add_assoc]
  rw [← hh,← card_univ]
  refine card_le_card_of_injOn (fun p => (p.1.1,f p)) (fun _ _ => mem_univ _) ?_
  intro p hp u hu he
  apply base_equal _ (Prod.mk.inj he).1
  apply Subtype.ext
  rw [← hv p hp,← hv u hu,(Prod.mk.inj he).2]

lemma shell_sum (f : Frame W k → ℝ) {A : ℝ} (ha : 0 ≤ A)
    (hf : ∀ p ∈ frameOff W k, (Fintype.card F:ℝ)^(k+(baseC p).val.natDegree)*f p ≤ A) :
    (∑ p ∈ frameOff W k, f p) ≤ (k:ℝ) * (Fintype.card F*A) := by
  let q : ℝ := Fintype.card F
  have hq : 0 < q := by unfold q;positivity
  have h (j : ℕ) :
      (∑ p ∈ shell W k j, f p) ≤ q*A := by
    have h1 (p : Frame W k) (hp : p ∈ shell W k j) : f p ≤ A/q^(k+j) := by
      rw [le_div_iff₀ (by positivity),mul_comm,← (mem_filter.mp hp).2]
      exact hf p (mem_filter.mp hp).1
    apply le_trans (sum_le_card_nsmul _ _ _ h1)
    rw [nsmul_eq_mul]
    have h2 : ((shell W k j).card:ℝ) ≤ q^(k+j+1) := by unfold q;exact_mod_cast shell_size W k j
    apply le_trans (mul_le_mul_of_nonneg_right h2 (by positivity))
    rw [pow_succ]
    exact le_of_eq (by field_simp)
  have hm (p) (hp : p ∈ frameOff W k) : (baseC p).val.natDegree ∈ range k :=
    mem_range.mpr (depth_lt hp)
  rw [← sum_fiberwise_of_maps_to (g := fun p => (baseC p).val.natDegree) hm]
  exact (sum_le_card_nsmul _ _ _ (fun j _ => h j)).trans_eq (by simp [q])

def group (L : Form F[X]) (D : F[X]) (s t : Fin k → F) (H δ x N : ℕ) :=
  ∑ G ∈ monicDivisors D, ∑ w ∈ pool L D G H δ N, energy L w G D s t H δ x

def overall (q K N r : ℝ) (H δ x M k : ℕ) :=
  ((r+1)*K)*(limit q K N H δ x M k*((N+1)^3*K))

lemma sum_bound {X Y : Type} [Fintype X] (T : X → Finset Y) (f g : X → Y → ℝ)
    {q c a b : ℝ} (hc : 0 ≤ c) (hf : ∀ x, ∀ y ∈ T x, q*f x y ≤ g x y*c)
    (hg : (∑ x, ∑ y ∈ T x, g x y) ≤ a*b) :
    q*(∑ x, ∑ y ∈ T x, f x y) ≤ a*(b*c) := by
  rw [← mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_right hg hc)
  simp only [mul_sum,sum_mul]
  exact sum_le_sum fun x _ => sum_le_sum (hf x)

theorem group_cost (hp : Ledger.Layout H δ (x₀-H) M₀) (hs : shapeAt L s t)
    (hx : 1 ≤ x₀) (he : k+2*r+1 = x₀)
    (hψ : ψ ≠ 1) (ht : Data.bound k (H+δ) x₀ ≤ N) (hk : lossAt F N K) :
    (Fintype.card F:ℝ)^(k+L.S.natDegree) *
      (∑ D : M F r, group L D.val s t H δ x₀ N) ≤
      (Fintype.card F:ℝ)^r * overall (Fintype.card F) K N r H δ x₀ M₀ k := by
  have ht' : L.S.natDegree ≤ N := (depth hs).trans (by unfold Data.bound at ht;omega)
  unfold overall group
  refine sum_bound (fun D : M F r => monicDivisors D.val)
    (fun D G => ∑ w ∈ pool L D.val G H δ N, energy L w G D.val s t H δ x₀)
    (fun _ G => scale G L.S 0) ?_ ?_ (divisor_average hk hs.1 ht' r)
  · unfold limit factor₄ factor₁ factor₂ factor₃ factor₀
    positivity
  intro D G hG
  obtain ⟨hg,hv⟩ := (mem_monicDivisors_iff D.property.1.ne_zero).mp hG
  rw [← mul_assoc (scale ..)]
  exact pool_cost hp hs hx (by rw [D.property.2];exact he) D.property.1 hg hv hψ ht hk


def chargeAll (q K N : ℝ) (H δ x M k r : ℕ) :=
  (k:ℝ)*(q*(q^r*overall q K N r H δ x M k))

lemma overall_nonneg (F : Type) [Field F] [Fintype F] (K N H δ x M k r : ℕ) :
    0 ≤ (Fintype.card F:ℝ)^r*overall (Fintype.card F) K N r H δ x M k := by
  unfold overall limit factor₄ factor₃ factor₂ factor₁ factor₀
  positivity

theorem frame_cost (hp : Ledger.Layout H δ (x₀-H) M₀) (W : F[X])
    (hx : 1 ≤ x₀) (he : k+2*r+1 = x₀)
    (hψ : ψ ≠ 1) (ht : Data.bound k (H+δ) x₀ ≤ N) (hk : lossAt F N K) :
    (∑ D : M F r, ∑ p ∈ frameOff W k, group (formAt p) D.val p.1.1 p.1.2 H δ x₀ N) ≤
      chargeAll (Fintype.card F) K N H δ x₀ M₀ k r := by
  rw [sum_comm]
  refine shell_sum (W := W) (k := k) (fun p => ∑ D : M F r,
    group (formAt p) D.val p.1.1 p.1.2 H δ x₀ N) (overall_nonneg F K N H δ x₀ M₀ k r) ?_
  intro p hp'
  have hs : shapeAt (formAt p) p.1.1 p.1.2 := ⟨(mem_filter.mp hp').2,base_shape p⟩
  have hh := group_cost hp hs hx he hψ ht hk
  rw [show (baseC p).val = (formAt p).S from rfl]
  exact hh

end Shell
end Central
end DswBreach.Switch
end
end

/- CutCauchy -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Switch
open DswBreach.Cells DswBreach.Flags DswBreach.DualRows
open OddTwin OddTwin.Char3ReflectionEngine
variable {F : Type} [Field F] {P S E B I C D J a b x y : F[X]} {L : Form F[X]}
variable {i j k d z H r n : ℕ}

open FruitG1.LeftGram FruitG1.Cusp FruitG1.Selberg FruitG1.Dispersion
variable {s : Fin k → F} {μ ν G A R Y : F[X]} {l m : ℕ}

variable [Fintype F] {T : Finset F[X]} {g : Mat F[X]} {K : ℕ}

variable {w : Cut F} {h : Split L a b w} {U Z f : F[X]}


namespace Central
open FruitG1.Collapse Reciprocal Roof
variable {N : ℕ} {p : F[X]}

open Block Ledger Ledger.Data Atlas DswBreach.Duplicates

namespace Shell
variable {t : Fin k → F} {o : Data} {δ x₀ M₀ : ℕ} {ψ : AddChar F ℂ}


def charge (w : Cut F) (x : ℝ) :=
  (Fintype.card F:ℝ)^(2*w.2.1.natDegree)*x^2

lemma price_sq (w : Cut F) (G : F[X]) (x : ℝ) :
    (price w*(moebius F G:ℝ)*x)^2 ≤ charge w x := by
  have hh : |price w*(moebius F G:ℝ)| ≤ (Fintype.card F:ℝ)^w.2.1.natDegree := by
    simp only [price,abs_mul,abs_pow,Nat.abs_cast]
    have h1 := mu_bound (F := F) w.1
    have h2 := mu_bound (F := F) w.2.2
    have h3 := mu_bound (F := F) G
    simpa using mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul h1 h2
      (abs_nonneg _) (by norm_num)) (by positivity :
        0 ≤ (Fintype.card F:ℝ)^w.2.1.natDegree)) h3 (abs_nonneg _) (by positivity)
  rw [mul_pow,charge,two_mul,pow_add,← sq]
  exact mul_le_mul_of_nonneg_right (square_of_abs hh) (sq_nonneg _)

omit [Fintype F] in
lemma layers_card (ha : (monicDivisors a).card ≤ K) (hb : (monicDivisors b).card ≤ K)
    (D : F[X]) : (goodCuts D a b).card ≤ K^3 := by
  apply le_trans (card_filter_le ..)
  simp only [Switch.layers,card_sigma,sum_const,nsmul_eq_mul]
  rw [show K^3 = K*(K*K) by ring]
  exact Nat.mul_le_mul hb (Nat.mul_le_mul ha ha)

lemma cauchy {X : Type} (S : Finset X) (f : X → ℝ) (n : ℕ) (h : S.card ≤ n) :
    (∑ x ∈ S, f x)^2 ≤ (n:ℝ)*∑ x ∈ S, f x^2 := by
  have h₁ : (∑ x ∈ S, f x)^2 ≤ (S.card:ℝ)*∑ x ∈ S, f x^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) f
  exact h₁.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (by positivity))

lemma cut_cauchy (ha : (monicDivisors a).card ≤ K) (hb : (monicDivisors b).card ≤ K)
    (hd : (monicDivisors D).card ≤ K) (f : Cut F → F[X] → ℝ) :
    (∑ w ∈ goodCuts D a b, ∑ G ∈ monicDivisors D, price w*(moebius F G:ℝ)*f w G)^2 ≤
      (K:ℝ)^4 * ∑ G ∈ monicDivisors D, ∑ w ∈ goodCuts D a b, charge w (f w G) := by
  rw [sum_comm]
  apply le_trans (cauchy _ _ _ hd)
  rw [show (K:ℝ)^4 = K*((K:ℝ)^3) by ring,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_sum]
  refine sum_le_sum fun G _ => ?_
  apply le_trans (cauchy _ _ _ (layers_card ha hb D))
  rw [Nat.cast_pow]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun w _ => price_sq w G _) (by positivity)

lemma good_sub (ha : a ≠ 0) (hb : b ≠ 0) (ha' : a.natDegree ≤ N)
    (hb' : b.natDegree ≤ N) (D : F[X]) :
    goodCuts D a b ⊆ allCuts F N := by
  have h1 {a : F[X]} (ha : a ≠ 0) (ha' : a.natDegree ≤ N) :
      monicDivisors a ⊆ through F N := by
    intro P hP
    obtain ⟨hm,hv⟩ := (mem_monicDivisors_iff ha).mp hP
    exact mem_through.mpr ⟨hm,(natDegree_le_of_dvd hv ha).trans ha'⟩
  intro w hw
  obtain ⟨h₂,h₃⟩ := mem_sigma.mp (mem_filter.mp hw).1
  obtain ⟨h₄,h₅⟩ := mem_sigma.mp h₃
  exact mem_sigma.mpr ⟨h1 hb hb' h₂,mem_sigma.mpr ⟨h1 ha ha' h₄,h1 ha ha' h₅⟩⟩


lemma too_long (hz : z < f.natDegree) (I W : F[X]) :
    long F z f I W = 0 := by
  have h1 : fiber (monics F z) f I W = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun P hp => ?_
    obtain ⟨him,hf,_⟩ := mem_filter.mp hp
    obtain ⟨hm,he⟩ := mem_monics.mp him
    exact hz.not_ge ((natDegree_le_of_dvd hf hm.ne_zero).trans he.le)
  rw [long,h1]
  simp

lemma too_large (hi : w.2.1.Monic) (hz : z < (G*factor w).natDegree) :
    difference D z δ H L a b A R w G = 0 := by
  have h1 (W : F[X]) : flipped z (G*factor w) w.2.1 W = 0 := by
    rw [← flip_all hi]
    split
    · rfl
    exact too_long hz _ _
  simp [difference,partSum,localTest,h1,too_long hz]

def big (L : Form F[X]) (a b : F[X]) (δ : ℕ) (w : Cut F) :=
  ∃ h : Split L a b w, ¬ small h δ

lemma either_zero (hw : w ∈ goodCuts D a b) (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : ¬ eligible L D G H δ w) (hh : ¬ big L a b δ w) :
    difference D (H+δ) δ H L a b A R w G = 0 := by
  by_cases h : Live L a b w
  · obtain ⟨h'⟩ := split_exists ha hb (mem_filter.mp hw).1 h
    by_cases hz : H+δ < (G*factor w).natDegree
    · exact too_large h'.im hz
    exact False.elim (hc ⟨le_of_not_gt hz,(mem_filter.mp hw).2,a,b,h',by
      by_contra h0
      exact hh ⟨h',h0⟩⟩)
  exact not_active h _ _ _ _ _ _ _

end Shell
end Central
end DswBreach.Switch
end
end

/- CutRows -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Switch
open DswBreach.Cells DswBreach.Flags DswBreach.DualRows
open OddTwin OddTwin.Char3ReflectionEngine
variable {F : Type} [Field F] {P S E B I C D J a b x y : F[X]} {L : Form F[X]}
variable {i j k d z H r n : ℕ}

open FruitG1.LeftGram FruitG1.Cusp FruitG1.Selberg FruitG1.Dispersion
variable {s : Fin k → F} {μ ν G A R Y : F[X]} {l m : ℕ}

variable [Fintype F] {T : Finset F[X]} {g : Mat F[X]} {K : ℕ}

variable {w : Cut F} {h : Split L a b w} {U Z f : F[X]}


namespace Central
open FruitG1.Collapse Reciprocal Roof
variable {N : ℕ} {p : F[X]}

open Block Ledger Ledger.Data Atlas DswBreach.Duplicates

namespace Shell
variable {t : Fin k → F} {o : Data} {δ x₀ M₀ : ℕ} {ψ : AddChar F ℂ}


variable {W : F[X]}

def cell (L : Form F[X]) (G D : F[X]) (s t : Fin k → F)
    (H δ d : ℕ) (μ ν a b : F[X]) (w : Cut F) :=
  charge w (fieldGap L w G D s t (H+δ) δ H d μ ν a b)

def light (L : Form F[X]) (D : F[X]) (s t : Fin k → F)
    (H δ d N : ℕ) (μ ν a b : F[X]) :=
  ∑ G ∈ monicDivisors D, ∑ w ∈ pool L D G H δ N, cell L G D s t H δ d μ ν a b w

def heavy (L : Form F[X]) (D : F[X]) (s t : Fin k → F)
    (H δ d : ℕ) (μ ν a b : F[X]) :=
  ∑ G ∈ monicDivisors D, ∑ w ∈ (goodCuts D a b).filter (big L a b δ),
    cell L G D s t H δ d μ ν a b w

lemma cell_split (ha : a ≠ 0) (hb : b ≠ 0) (ha' : a.natDegree ≤ N)
    (hb' : b.natDegree ≤ N) (D G : F[X]) (s t : Fin k → F)
    (H δ d : ℕ) (μ ν : F[X]) :
    (∑ w ∈ goodCuts D a b, cell L G D s t H δ d μ ν a b w) ≤
      (∑ w ∈ pool L D G H δ N, cell L G D s t H δ d μ ν a b w) +
      ∑ w ∈ (goodCuts D a b).filter (big L a b δ), cell L G D s t H δ d μ ν a b w := by
  let f := cell L G D s t H δ d μ ν a b
  have h0 (w : Cut F) : 0 ≤ f w := by unfold f cell charge;positivity
  rw [← sum_filter_add_sum_filter_not (goodCuts D a b) (eligible L D G H δ) f]
  apply add_le_add
  · exact sum_le_sum_of_subset_of_nonneg
      (filter_subset_filter _ (good_sub ha hb ha' hb' D)) (fun _ _ _ => h0 _)
  rw [sum_filter,sum_filter]
  refine sum_le_sum fun w hw => ?_
  by_cases he : big L a b δ w
  · simp [he]
    split <;> first | exact le_rfl | exact h0 _
  by_cases hc : eligible L D G H δ w
  · simp [hc,he]
  simp only [ite_eq_left (show ¬ eligible L D G H δ w from hc),ite_eq_right he,f,cell,charge,fieldGap]
  rw [either_zero hw ha hb hc he]
  simp

lemma deviation_sq (hd : D.Monic) (hk : lossAt F N K)
    (ha : a ≠ 0) (hb : b ≠ 0) (ha' : a.natDegree ≤ N)
    (hb' : b.natDegree ≤ N) (hd' : D.natDegree ≤ N) (s t : Fin k → F)
    (H δ d : ℕ) (μ ν : F[X]) :
    (∑ w ∈ goodCuts D a b, ∑ G ∈ monicDivisors D,
      price w*(moebius F G:ℝ)*fieldGap L w G D s t (H+δ) δ H d μ ν a b)^2 ≤
        (K:ℝ)^4 * (light L D s t H δ d N μ ν a b + heavy L D s t H δ d μ ν a b) := by
  let f (w : Cut F) (G : F[X]) := fieldGap L w G D s t (H+δ) δ H d μ ν a b
  apply le_trans (cut_cauchy (hk a ha ha') (hk b hb hb') (hk D hd.ne_zero hd') f)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [light,heavy,← sum_add_distrib]
  exact sum_le_sum fun G _ => cell_split ha hb ha' hb' D G s t H δ d μ ν

def row (L : Frame W k) (D : F[X]) (H δ d N : ℕ) (u v : Tag F m r) :=
  light (formAt L) D L.1.1 L.1.2 H δ d N u.2.val v.2.val u.1.val v.1.val
def excessAt (L : Frame W k) (D : F[X]) (H δ d : ℕ) (u v : Tag F m r) :=
  heavy (formAt L) D L.1.1 L.1.2 H δ d u.2.val v.2.val u.1.val v.1.val

lemma deviation_row (hd : D.Monic) (hk : lossAt F N K) (hm : m ≤ N)
    (hr : D.natDegree ≤ N) (p : Frame W k) (H δ d : ℕ)
    {u v : Tag F m r} (hu : u ∈ testSet F m r) (hv : v ∈ testSet F m r) :
    (deviation D (H+δ) δ H d p u v)^2 ≤
      (K:ℝ)^4 * (row p D H δ d N u v + excessAt p D H δ d u v) := by
  have ha := (mem_filter.mp (mem_product.mp hu).1).2
  have hb := (mem_filter.mp (mem_product.mp hv).1).2
  have h1 := (mem_lt_iff ha).mp u.1.property
  have h2 := (mem_lt_iff hb).mp v.1.property
  rw [deviation_eq hd p u v ha hb]
  exact deviation_sq (L := formAt p) hd hk ha hb (by omega) (by omega) hr _ _ _ _ _ _ _

end Shell
end Central
end DswBreach.Switch
end
end

/- SmallTotal -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Switch
open DswBreach.Cells DswBreach.Flags DswBreach.DualRows
open OddTwin OddTwin.Char3ReflectionEngine
variable {F : Type} [Field F] {P S E B I C D J a b x y : F[X]} {L : Form F[X]}
variable {i j k d z H r n : ℕ}

open FruitG1.LeftGram FruitG1.Cusp FruitG1.Selberg FruitG1.Dispersion
variable {s : Fin k → F} {μ ν G A R Y : F[X]} {l m : ℕ}

variable [Fintype F] {T : Finset F[X]} {g : Mat F[X]} {K : ℕ}

variable {w : Cut F} {h : Split L a b w} {U Z f : F[X]}


namespace Central
open FruitG1.Collapse Reciprocal Roof
variable {N : ℕ} {p : F[X]}

open Block Ledger Ledger.Data Atlas DswBreach.Duplicates

namespace Shell
variable {t : Fin k → F} {o : Data} {δ x₀ M₀ : ℕ} {ψ : AddChar F ℂ}


variable {W : F[X]}

lemma exchange {X Y Z R : Type} (A : Finset X) (B : Finset Y) (C : Finset Z)
    (D : Z → Finset R) (f : X → Y → Z → R → ℝ) :
    (∑ x ∈ A, ∑ y ∈ B, ∑ z ∈ C, ∑ w ∈ D z, f x y z w) =
      ∑ z ∈ C, ∑ w ∈ D z, ∑ x ∈ A, ∑ y ∈ B, f x y z w := by
  simp_rw [sum_comm (s := B) (t := C)]
  rw [sum_comm (s := A) (t := C)]
  refine sum_congr rfl fun z _ => ?_
  simp_rw [sum_comm (s := B) (t := D z)]
  rw [sum_comm]

lemma resize {j m : ℕ} (hm : j = m) (f : F[X] → F[X] → ℝ) :
    (∑ a ∈ frequencies F j, ∑ b ∈ frequencies F j, f a.val b.val) =
      ∑ a ∈ nz F m, ∑ b ∈ nz F m, f a.val b.val := by
  subst j
  rfl

lemma row_energy (p : Frame W k) (D : F[X]) (H δ x N : ℕ) :
    let r := D.natDegree
    let m := δ+r+k+1
    (∑ u ∈ testSet F (m+r) r, ∑ v ∈ testSet F (m+r) r,
      row p D H δ (δ+r+k) N u v) =
      group (formAt p) D p.1.1 p.1.2 H δ x N := by
  dsimp only
  unfold row light group
  rw [exchange]
  refine sum_congr rfl fun G _ => sum_congr rfl fun w _ => ?_
  simp only [testSet,sum_product,cell,charge,energy]
  simp_rw [sum_comm (s := frequencies F _) (t := (univ : Finset (V F D.natDegree)))]
  simp only [← mul_sum]
  apply congrArg (fun x => (Fintype.card F:ℝ)^(2*w.2.1.natDegree)*x)
  exact sum_congr rfl fun μ _ => sum_congr rfl fun ν _ =>
    resize (Nat.add_sub_cancel _ _) (fun a b => (fieldGap (formAt p) w G D p.1.1 p.1.2
      (H+δ) δ H (δ+D.natDegree+k) μ.val ν.val a b)^2)

lemma index_eq (D : F[X]) (p : Frame W k) (H δ x N r : ℕ) (hr : D.natDegree = r) :
    (∑ u ∈ testSet F (δ+r+k+1+r) r, ∑ v ∈ testSet F (δ+r+k+1+r) r,
      row p D H δ (δ+r+k) N u v) =
      group (formAt p) D p.1.1 p.1.2 H δ x N := by
  subst r
  exact row_energy ..

theorem light_bound (hp : Ledger.Layout H δ (x₀-H) M₀) (W : F[X])
    (hx : 1 ≤ x₀) (he : k+2*r+1 = x₀)
    (hψ : ψ ≠ 1) (ht : Data.bound k (H+δ) x₀ ≤ N) (hk : lossAt F N K) :
    (∑ D : M F r, overRows W k (δ+x₀) r (fun p => row p D.val H δ (δ+r+k) N)) ≤
      chargeAll (Fintype.card F) K N H δ x₀ M₀ k r := by
  apply le_trans _ (frame_cost hp W hx he hψ ht hk)
  rw [show δ+x₀ = δ+r+k+1+r by omega]
  exact le_of_eq (sum_congr rfl fun D _ => sum_congr rfl fun p _ =>
    index_eq D.val p H δ x₀ N r D.property.2)

def bigTotal (W : F[X]) (H δ x k r : ℕ) :=
  ∑ D : M F r, overRows W k (δ+x) r (fun p => excessAt p D.val H δ (δ+r+k))

def squareTotal (W : F[X]) (H δ x k r : ℕ) :=
  ∑ D : M F r, overRows W k (δ+x) r (fun p u v =>
    (deviation D.val (H+δ) δ H (δ+r+k) p u v)^2)

theorem square_reduction (hp : Ledger.Layout H δ (x₀-H) M₀) (W : F[X])
    (hx : 1 ≤ x₀) (he : k+2*r+1 = x₀)
    (hψ : ψ ≠ 1) (ht : Data.bound k (H+δ) x₀ ≤ N) (hk : lossAt F N K) :
    squareTotal W H δ x₀ k r ≤ (K:ℝ)^4 *
      (chargeAll (Fintype.card F) K N H δ x₀ M₀ k r + bigTotal W H δ x₀ k r) := by
  have hm : δ+x₀ ≤ N := by unfold Data.bound at ht;omega
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (add_le_add_left (light_bound hp W hx he hψ ht hk) _) (by positivity))
  simp only [squareTotal,bigTotal,overRows,← sum_add_distrib,mul_sum]
  exact sum_le_sum fun D _ => sum_le_sum fun p _ => sum_le_sum fun u hu =>
    sum_le_sum fun v hv => deviation_row D.property.1 hk hm (by rw [D.property.2];omega)
      p H δ _ hu hv

end Shell
end Central
end DswBreach.Switch
end
end
