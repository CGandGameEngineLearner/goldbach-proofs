import Conjectures.Goldbach.DswBreachCut.HeavyTotal

/- TwistCommon -/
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

namespace Twist
variable {a₀ b₀ : F[X]} {W : F[X]}

def junction (S a : F[X]) := common (normalize S) a 0

omit [Fintype F] in
lemma junction_monic (hs : S ≠ 0) (a : F[X]) : (junction S a).Monic :=
  common_monic (monic_normalize hs) _ _

omit [Fintype F] in
lemma junction_left (S a : F[X]) : junction S a ∣ S :=
  (normalize_associated _).dvd_iff_dvd_right.mp (dvd_common.mp (dvd_refl (junction S a))).1

omit [Fintype F] in
lemma common_multiple (hs : A ∣ D^2*S) (ha : A ∣ D^2*a) :
    A ∣ D^2*junction S a := by
  have h : EuclideanDomain.gcd S a ∣ junction S a :=
    dvd_common.mpr ⟨(normalize_associated _).dvd_iff_dvd_right.mpr
      (EuclideanDomain.gcd_dvd_left _ _),EuclideanDomain.gcd_dvd_right _ _,dvd_zero _⟩
  apply dvd_trans _ (mul_dvd_mul_left (D^2) h)
  rw [EuclideanDomain.gcd_eq_gcd_ab,mul_add,← mul_assoc _ S,← mul_assoc _ a]
  exact dvd_add (dvd_mul_of_dvd_left hs _) (dvd_mul_of_dvd_left ha _)

omit [Fintype F] in
lemma strip (T : Form F[X]) (hs : A ∣ -D^2*T.S) (hu : A ∣ -D*(T.u*a+T.S*x)) :
    A ∣ D^2*a := by
  rw [neg_mul,dvd_neg] at hs hu
  obtain ⟨m,n,he⟩ := primitive T
  obtain ⟨u,hu⟩ := hu
  obtain ⟨s,hs⟩ := hs
  exact ⟨s*(m*a-n*x)+D*n*u,by
    linear_combination (m*a-n*x)*hs + D*n*hu - D^2*a*he⟩

lemma common_parameter (p : Parameters h D a₀ b₀)
    (hs : A ∣ p.quad.S) (hu : A ∣ p.quad.U) :
    A ∣ D^2*junction L.S a := by
  have h1 : A ∣ D^2*h.u := strip h.adj.N hs hu
  have h2 : A ∣ -D^2*h.adj.N.S := hs
  rw [neg_mul,dvd_neg] at h2
  apply common_multiple
  · exact h2.trans (mul_dvd_mul_left _ ⟨_,h.adj.base.trans (mul_comm ..)⟩)
  have h3 : h.u ∣ a := ⟨_,h.au.trans (mul_comm ..)⟩
  exact h1.trans (mul_dvd_mul_left _ h3)

lemma regular (p : Parameters h D a₀ b₀) (hs : L.S ≠ 0) (hd : D.Monic) (hg : G.Monic)
    (hv : G ∣ D) (ha : a ≠ 0) (hb : b ≠ 0)
    (hn : G.natDegree + (2*D.natDegree + L.S.natDegree) + p.quad.det.natDegree ≤ N) :
    p.quad.Regular G (D^2*junction L.S a) N := by
  have hh := p.s_ne hd hs
  have hh' := p.det_ne hd ha hb
  have h1 := natDegree_le_of_dvd
    (show h.adj.N.S ∣ L.S from ⟨h.U,h.adj.base.trans (mul_comm ..)⟩) hs
  have h2 : p.quad.S.natDegree ≤ 2*D.natDegree+L.S.natDegree := by
    change (-D^2*h.adj.N.S).natDegree ≤ _
    apply natDegree_mul_le.trans
    rw [natDegree_neg,natDegree_pow]
    omega
  refine ⟨hg,p.step hv,mul_ne_zero (mul_ne_zero hg.ne_zero hh) hh',?_,
    fun _ => common_parameter p, mul_ne_zero (pow_ne_zero _ hd.ne_zero)
      (junction_monic hs a).ne_zero,?_⟩
  · rw [Quad.support,natDegree_mul (mul_ne_zero hg.ne_zero hh) hh',
      natDegree_mul hg.ne_zero hh]
    omega
  have h3 := natDegree_le_of_dvd (junction_left L.S a) hs
  apply natDegree_mul_le.trans
  rw [natDegree_pow]
  omega

end Twist

end Atlas
end Central
end DswBreach.Switch
end
end

/- TwistPower -/
section
noncomputable section
namespace DswBreach.Switch.Ledger
open Roof.Block Reciprocal


namespace Data
variable (o : Data)

def gain := min (min (2*o.i) (2*o.j)) (o.n-o.p-2)
def active := o.I+o.B+o.C+2*o.r+o.p+o.M+4 < (o.x-o.H)
def point := 2*o.δ+2*o.r+o.p+o.M+4-(o.x-o.H)

lemma point_eq : o.point+(o.x-o.H) = 2*o.δ+2*o.r+o.p+o.M+4 := by
  have := o.setup.spread
  unfold point
  omega

lemma point_plain (h : ¬ o.active) : o.I+(o.i+o.j) ≤ o.point := by
  have := o.point_eq
  have := o.left
  have := o.right
  unfold active at h
  omega

lemma gain_valid (h : o.active) :
    o.gain ≤ 2*o.i ∧ o.gain ≤ 2*o.j ∧ o.gain+o.p+2 ≤ o.n := by
  unfold gain
  unfold active at h
  have := o.height
  omega

lemma high_point (h : o.active) :
    2*(o.I+(o.i+o.j+(o.n-o.i)+(o.n-o.j)))+2*o.r ≤ 2*o.point+o.gain := by
  have := o.setup.point
  have := o.setup.spread
  have := o.left
  have := o.right
  have := o.height
  have := o.point_eq
  unfold gain
  unfold active at h
  omega

lemma center_point :
    o.I+(o.i+o.j-o.top+2*o.r) ≤ o.point := by
  have := o.gr
  have := o.setup.spread
  have := o.left
  have := o.right
  have := o.depth
  have := o.key
  have := o.cut
  have := o.full
  have := o.height
  have := o.point_eq
  have hs : (o.x-o.H)-(o.I+o.B+o.C+o.p+o.M+4) ≤ o.top := by
    rw [top,le_min_iff,le_min_iff,le_min_iff]
    refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> omega
  have he := Nat.sub_le_iff_le_add.mp hs
  have ha : o.top ≤ o.i := min_le_of_left_le (min_le_left ..)
  omega

lemma support_size :
    o.g+(2*o.r+o.s)+(2*o.r+o.m+o.v) ≤ bound o.k (o.H+o.δ) o.x := by
  have := o.depth
  have := o.key
  have := o.gr
  have := o.horiz
  have := o.vert
  unfold bound
  omega

end Data

end DswBreach.Switch.Ledger
end
end

/- TwistCost -/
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

namespace Twist
variable {a₀ b₀ : F[X]} {W : F[X]}

variable {q κ : ℝ} {j₀ : ℕ}

def oscCost (K N : ℝ) := (N+1)*((N+1)*K^5*(N+1))
def mainCost (K N : ℝ) := (N+2)*((N+1)*factor₀ K N)
def cost (K N : ℝ) := oscCost K N+mainCost K N+(K+K^3)

lemma sqrt_exp {q : ℝ} {a b c d : ℕ} (hq : 1 ≤ q) (h : 2*a+b ≤ 2*c+d) :
    q^a*Real.sqrt (q^b) ≤ q^c*Real.sqrt (q^d) := by
  have hq' : 0 ≤ q := by linarith
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),
    ← pow_mul,← pow_mul,← pow_add,← pow_add]
  exact pow_le_pow_right₀ hq (by omega)

lemma scale_sqrt {a b c d e : ℕ} {x y : ℝ} (hq : 1 ≤ q) (hy : 0 ≤ y)
    (h : x*Real.sqrt (q^b) ≤ y*(q^c*Real.sqrt (q^d))) (he : 2*(a+c)+d ≤ 2*e+b) :
    q^a*x ≤ y*q^e := by
  have hq' : 0 < q := by linarith
  apply le_of_mul_le_mul_right _ (by positivity : 0 < Real.sqrt (q^b))
  rw [mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left h (by positivity))
  rw [mul_left_comm,mul_assoc y,← mul_assoc (q^a),← pow_add]
  exact mul_le_mul_of_nonneg_left (sqrt_exp hq he) hy

lemma high_scalar (h : o.active) (hq : 1 ≤ q) (hK : 0 ≤ κ)
    (hn : o.n ≤ N) (hi : o.i ≤ N) {x : ℝ} {r₀ : ℕ}
    (hr : r₀ ≤ 2*o.r+j₀)
    (he : x*Real.sqrt (q^o.gain) ≤ ((o.n:ℝ)+1) *
      Quad.bandCost κ q o.i o.j o.n (o.n-o.i) (o.n-o.j) r₀) :
    q^o.I*x ≤ oscCost κ N*q^(o.point+j₀) := by
  have h0 : 0 ≤ q := by linarith
  have hi' : (o.i:ℝ) ≤ N := by exact_mod_cast hi
  have hn' : (o.n:ℝ) ≤ N := by exact_mod_cast hn
  rw [Quad.bandCost,← mul_assoc] at he
  apply le_trans (scale_sqrt (e := o.point+j₀) (a := o.I) hq (by positivity) he
    (by have := o.high_point h;omega))
  unfold oscCost
  gcongr

lemma price_step {u : ℕ} (hq : 1 ≤ q) (hK : 0 ≤ κ)
    (hn : o.g+max o.n o.l ≤ N) (hr : u ≤ 2*o.r+j₀) :
    price₀ κ q u o.g (max o.n o.l) ≤ factor₀ κ N*q^(2*o.r+j₀) := by
  have h0 : 0 ≤ q := by linarith
  have hm := Nat.cast_le (α := ℝ) |>.mpr hn
  unfold price₀ factor₀
  rw [add_mul,one_mul,mul_right_comm κ ((N:ℝ)+1)]
  apply add_le_add _ (one_le_pow₀ hq)
  gcongr

lemma center_scalar (hq : 1 ≤ q) (hK : 0 ≤ κ)
    (hn : o.g+max o.n o.l ≤ N) (hi : o.i ≤ N) {x : ℝ} {r₀ : ℕ}
    (hr : r₀ ≤ 2*o.r+j₀)
    (he : x ≤ ((o.n:ℝ)+2)*(((o.i:ℝ)+1)*q^(o.i+o.j-o.top)*
      price₀ κ q r₀ o.g (max o.n o.l))) :
    q^o.I*x ≤ mainCost κ N*q^(o.point+j₀) := by
  have hq' : 0 ≤ q := by linarith
  have hi' : (o.i:ℝ) ≤ N := by exact_mod_cast hi
  have hn' : (o.n:ℝ) ≤ N := Nat.cast_le.mpr (by omega)
  have hh := price_step hq hK hn hr
  have hh' : 0 ≤ price₀ κ q r₀ o.g (max o.n o.l) := by unfold price₀;positivity
  have := hh'.trans hh
  apply le_trans (mul_le_mul_of_nonneg_left he (by positivity))
  apply le_trans (b := q^o.I * (((N:ℝ)+2)*(((N:ℝ)+1)*q^(o.i+o.j-o.top)*
    (factor₀ κ N*q^(2*o.r+j₀)))))
  · gcongr
  have hpow : o.I+(o.i+o.j-o.top)+(2*o.r+j₀) ≤ o.point+j₀ := by have := o.center_point;omega
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq hpow)
    (by unfold mainCost factor₀;positivity))
  unfold mainCost
  simp only [pow_add]
  exact le_of_eq (by ring)

end Twist

end Atlas
end Central
end DswBreach.Switch
end
end

/- TwistBoard -/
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

namespace Twist
variable {a₀ b₀ : F[X]} {W : F[X]}
variable {Q : Quad F} {j₀ : ℕ}

structure Board (o : Data) (Q : Quad F) (G R : F[X]) (N K j₀ : ℕ) : Prop where
  reg : Q.Regular G R N
  det : Q.det ≠ 0
  tau : (monicDivisors Q.det).card ≤ K
  depth : G.natDegree = o.g
  small : R.natDegree ≤ 2*o.r+j₀
  coeff : Q.S ≠ 0
  range₀ : Q.S.natDegree ≤ N
  fits : o.Fits N
  length : o.rest+o.n ≤ N
  deficit : Q.Deficit o.i o.j o.rest (o.n-o.i) (o.n-o.j)
  height : Q.height o.i o.j o.rest o.n
  cross : o.n ≠ 0 → o.k+(Q.S.natDegree+o.i+o.j) = o.s+(o.rest+o.n)

omit [Fintype F] in
lemma mix_room (b : Board o Q G R N K j₀) :
    room Q o.i o.j o.rest o.l o.top := by
  by_cases he : o.top = 0
  · exact Or.inl he
  right
  have hc := b.cross (by unfold Data.top at he;omega)
  have hd := o.depth
  unfold Data.top at *
  exact ⟨min_le_of_left_le (min_le_left ..),min_le_of_left_le (min_le_right ..),
    min_le_of_right_le (min_le_left ..),by omega⟩

lemma board_center (b : Board o Q G R N K j₀) :
    (Fintype.card F:ℝ)^o.I * |Q.central G o.i o.j o.rest o.l o.n| ≤
      mainCost K N*(Fintype.card F:ℝ)^(o.point+j₀) := by
  have hq : 1 ≤ (Fintype.card F:ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have hm := major_of b.reg.monic b.det b.reg.ne b.reg.common o.l o.n
  have hh : Q.allowance G R (max o.n o.l) ≤
      price₀ K (Fintype.card F) R.natDegree o.g (max o.n o.l) := by
    unfold Quad.allowance price₀
    rw [b.depth]
    have ht := Nat.cast_le (α := ℝ) |>.mpr b.tau
    gcongr
  exact center_scalar hq (by positivity) b.fits.1 b.fits.2 b.small
    (Central.center_le b.coeff (mix_room b) (hm.mono hh))

lemma board_high (b : Board o Q G R N K j₀) (ho : Odd (Fintype.card F))
    (hψ : ψ ≠ 1) (hk : lossAt F N K) (ha : o.active) :
    (Fintype.card F:ℝ)^o.I * |Q.high G o.i o.j o.rest o.n| ≤
      oscCost K N*(Fintype.card F:ℝ)^(o.point+j₀) := by
  have hq : 1 ≤ (Fintype.card F:ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have hn := b.length
  have ht : o.n ≤ N := by omega
  obtain ⟨hi,hj,hg⟩ := o.gain_valid ha
  have hd := o.depth
  have hc := b.cross (by omega)
  exact high_scalar ha hq (by positivity) ht b.fits.2 b.small
    (Q.high_bound ho hψ hk b.reg ht b.deficit (by omega) (by omega) hi hj (by omega))

theorem board_point (b : Board o Q G R N K j₀) (ho : Odd (Fintype.card F))
    (hψ : ψ ≠ 1) (hk : lossAt F N K) :
    (Fintype.card F:ℝ)^o.I *
      |Q.high G o.i o.j o.rest o.n+Q.central G o.i o.j o.rest o.l o.n| ≤
        cost K N*(Fintype.card F:ℝ)^(o.point+j₀) := by
  have hq : 1 ≤ (Fintype.card F:ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  rw [cost,add_mul,add_mul]
  by_cases ha : o.active
  · apply le_add_of_le_of_nonneg _ (by positivity)
    apply le_trans (mul_le_mul_of_nonneg_left (abs_add_le ..) (by positivity))
    rw [mul_add]
    exact add_le_add (board_high b ho hψ hk ha) (board_center b)
  apply le_add_of_nonneg_of_le (by unfold oscCost mainCost factor₀;positivity)
  have h1 : G.natDegree+o.l ≤ N := by rw [b.depth];have := b.fits.1;omega
  apply le_trans (mul_le_mul_of_nonneg_left
    (rough_bound Q hk b.reg.monic b.coeff b.range₀ h1 b.height b.length) (by positivity))
  rw [← mul_assoc,← pow_add,mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq (by have := o.point_plain ha;omega))
    (by positivity)

end Twist

end Atlas
end Central
end DswBreach.Switch
end
end

/- TwistLayout -/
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

namespace Twist
variable {a₀ b₀ : F[X]} {W : F[X]}
variable {Q : Quad F} {j₀ : ℕ}

omit [Fintype F] in
lemma variables_at (hc : Linked o h G D k d) (ha : a ∈ V F (d+1)) (hb : b ∈ V F (d+1)) :
    h.u ∈ V F o.m ∧ h.v ∈ V F o.v := by
  have h1 : o.m+(horizontal h).natDegree = d+1 := by
    rw [hc.hor_degree,o.first,o.level_eq,hc.word]
  have h2 : o.v+(vertical h).natDegree = d+1 := by
    rw [hc.ver_degree,o.last,o.level_eq,hc.word]
  refine ⟨(mul_lt_iff (horizontal_monic h).ne_zero _ _).mp ?_,
    (mul_lt_iff (vertical_monic h).ne_zero _ _).mp ?_⟩
  · rw [h1,horizontal,← h.au]
    exact ha
  rw [h2,vertical,← h.bv]
  exact hb

lemma det_size (hd : D.Monic) (ha : a ≠ 0) (hb : b ≠ 0)
    (p : Atlas h D s t d) (hu : h.u ∈ V F o.m) (hv : h.v ∈ V F o.v) (μ ν : F[X]) :
    (p.form h.u h.v μ ν).det.natDegree ≤ 2*D.natDegree+o.m+o.v := by
  have hn : h.u ≠ 0 := fun he => ha (h.au.trans (by rw [he,mul_zero]))
  have hn' : h.v ≠ 0 := fun he => hb (h.bv.trans (by rw [he,mul_zero]))
  have h1 := (mem_lt_iff hn).mp hu
  have h2 := (mem_lt_iff hn').mp hv
  have hd' := neg_ne_zero.mpr (pow_ne_zero 2 hd.ne_zero)
  rw [p.det,natDegree_mul (mul_ne_zero hd' hn) hn',natDegree_mul hd' hn,
    natDegree_neg,natDegree_pow]
  omega

lemma board_at (hc : Linked o h G D k d) (p : Atlas h D s t d)
    (hd : D.Monic) (hg : G.Monic) (hv : G ∣ D) (hs : shapeAt L s t)
    (hn : Data.bound k (o.H+o.δ) o.x ≤ N) (hk : lossAt F N K)
    (ha : a ≠ 0) (hb : b ≠ 0) (ha' : a ∈ V F (d+1)) (hb' : b ∈ V F (d+1)) (μ ν : F[X]) :
    Board o (p.form h.u h.v μ ν) G (D^2*junction L.S a) N K (junction L.S a).natDegree := by
  obtain ⟨h1,h2⟩ := variables_at hc ha' hb'
  have h3 := det_size (o := o) hd ha hb p h1 h2 μ ν
  have h0 := hc.layout p hd μ ν
  have h4 := o.support_size
  have h5 := o.max_degree
  rw [hc.depth,hc.lower,hc.coeff,hc.size] at h4
  rw [hc.depth] at h5
  let v := (p.block μ ν).params h.u h.v
  have hu₁ : horizontal h*h.u = a := h.au.symm
  have hv₁ : vertical h*h.v = b := h.bv.symm
  have h6 := regular v hs.1 hd hg hv (by rw [hu₁];exact ha) (by rw [hv₁];exact hb)
    (N := N) (by change G.natDegree+_+(p.form h.u h.v μ ν).det.natDegree ≤ N;omega)
  rw [congrArg (junction L.S) hu₁] at h6
  have hd₀ := v.det_ne hd (by rw [hu₁];exact ha) (by rw [hv₁];exact hb)
  have hi : o.i ≤ N := by have := o.left;unfold Data.bound at hn;omega
  have hl : o.rest+o.n ≤ N := h5.1.trans hn
  have hh : o.Fits N := ⟨h5.2.1.trans hn,hi⟩
  refine ⟨h6,hd₀,hk _ hd₀ (by omega),hc.lower.symm,?_,v.s_ne hd hs.1,?_,hh,hl,?_,?_,?_⟩
  · apply natDegree_mul_le.trans
    rw [natDegree_pow,hc.size]
  · have h7 := natDegree_le_of_dvd
      (show h.adj.N.S ∣ L.S from ⟨h.U,h.adj.base.trans (mul_comm ..)⟩) hs.1
    rw [p.form_S]
    apply natDegree_mul_le.trans
    rw [natDegree_neg,natDegree_pow]
    omega
  · apply (p.block μ ν).deficit hd hs h0.li.le h0.lj.le _ _ h0.ceiling
    · rwa [hu₁]
    rwa [hv₁]
  · apply (p.block μ ν).height hd hs h0.li.le h0.lj.le _ _ h0.ceiling
    · rwa [hu₁]
    rwa [hv₁]
  intro he
  have hb₀ : (p.block μ ν).Layout o.i o.j o.rest o.n :=
    ⟨h0.li,h0.lj,hc.exact_at p (.inr he) μ ν⟩
  rw [hc.depth,hc.coeff]
  exact hb₀.cross hd hs.1 h.u h.v

end Twist

end Atlas
end Central
end DswBreach.Switch
end
end

/- TwistGap -/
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

namespace Twist
variable {a₀ b₀ : F[X]} {W : F[X]}

open Shell
variable {x₀ M₀ : ℕ}

def rate (K N q : ℝ) (H δ r M : ℕ) :=
  cost K N*q^(2*(H+δ)+2*r+M+4)

def loss (S a : F[X]) (k : ℕ) :=
  (Fintype.card F:ℝ)^(k-S.natDegree) * scale (normalize S) a 0

lemma cost_nonneg {K N : ℝ} (hk : 0 ≤ K) (hn : 0 ≤ N) : 0 ≤ cost K N := by
  unfold cost oscCost mainCost factor₀
  positivity

lemma rate_nonneg (F : Type) [Field F] [Fintype F] (K N H δ r M : ℕ) :
    0 ≤ rate K N (Fintype.card F) H δ r M :=
  mul_nonneg (cost_nonneg (by positivity) (by positivity)) (by positivity)

lemma loss_one (S a : F[X]) (k : ℕ) : 1 ≤ loss S a k := by
  have hq : (1:ℝ) ≤ Fintype.card F := Nat.one_le_cast.mpr Fintype.card_pos
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hq) (one_le_pow₀ hq)

lemma scale_point {q A B : ℝ} (o : Data) (j : ℕ) (hq : 0 ≤ q)
    (h : q^o.I*|A| ≤ cost K N*q^(o.point+j)) (he : B = A*q^(o.H+o.H)) :
    q^(o.x-o.H)*(q^o.I*|B|) ≤ rate K N q o.H o.δ o.r o.M * (q^o.p*q^j) := by
  rw [he,abs_mul,abs_of_nonneg (pow_nonneg hq _),← mul_assoc (q^o.I)]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h (by positivity)) (by positivity))
  have h₁ : (o.x-o.H)+(o.point+j)+(o.H+o.H) = 2*(o.H+o.δ)+2*o.r+o.M+4+(o.p+j) := by
    have := o.point_eq
    omega
  unfold rate
  rw [mul_comm (q^(o.x-o.H)),mul_assoc _ (q^(o.H+o.H)),mul_assoc (cost ..),
    ← pow_add,← pow_add,← pow_add,mul_assoc (cost ..),← pow_add]
  exact le_of_eq (by congr 2;omega)

lemma split_eq (hc : Linked o h G D k d) (p : Atlas h D s t d)
    (hd : D.Monic) (hg : G.Monic) (hs : shapeAt L s t) (ha : a ∈ V F (d+1))
    (hb : b ∈ V F (d+1)) (μ ν : F[X]) :
    fieldGap L w G D s t (o.H+o.δ) o.δ o.H d μ ν a b =
    ((p.form h.u h.v μ ν).high G o.i o.j o.rest o.n +
      (p.form h.u h.v μ ν).central G o.i o.j o.rest o.l o.n)*(Fintype.card F:ℝ)^(o.H+o.H) := by
  obtain ⟨h1,h2⟩ := variables_at hc ha hb
  have ht := loose_gap (hc.size_at p hd hg) hd hs hg ⟨h.u,h1⟩ ⟨h.v,h2⟩ μ ν
  rw [← ht]
  change fieldGap _ _ _ _ _ _ _ _ _ _ _ _ _ _ = fieldGap L w G D s t (o.H+o.δ) o.δ o.H d μ ν
    (horizontal h*h.u) (vertical h*h.v)
  exact congrArg₂ (fieldGap L w G D s t (o.H+o.δ) o.δ o.H d μ ν) h.au h.bv

lemma point_linked (hc : Linked o h G D k d) (hd : D.Monic) (hg : G.Monic)
    (hv : G ∣ D) (hs : shapeAt L s t) (hcp : IsCoprime (factor w) D)
    (ho : Odd (Fintype.card F)) (hψ : ψ ≠ 1)
    (hn : Data.bound k (o.H+o.δ) o.x ≤ N) (hk : lossAt F N K)
    (ha : a ≠ 0) (hb : b ≠ 0) (ha' : a ∈ V F (d+1)) (hb' : b ∈ V F (d+1)) (μ ν : F[X]) :
    (Fintype.card F:ℝ)^(o.x-o.H)*((Fintype.card F:ℝ)^w.2.1.natDegree *
      |fieldGap L w G D s t (o.H+o.δ) o.δ o.H d μ ν a b|) ≤
      rate K N (Fintype.card F) o.H o.δ D.natDegree o.M * loss L.S a k := by
  obtain ⟨p⟩ := atlas_exists h hcp s t d
  have h₁ := board_point (board_at hc p hd hg hv hs hn hk ha hb ha' hb' μ ν) ho hψ hk
  have h₂ := scale_point o _ (by positivity) h₁ (split_eq hc p hd hg hs ha' hb' μ ν)
  have h3 : o.p = k-L.S.natDegree := by rw [← hc.depth,← hc.coeff];have := o.depth;omega
  rw [h3,hc.size,hc.I] at h₂
  exact h₂


lemma point_small (hp : Ledger.Layout H δ (x₀-H) M₀) (hs : shapeAt L s t)
    (hx : 1 ≤ x₀) (he : k+2*D.natDegree+1 = x₀)
    (hd : D.Monic) (hg : G.Monic) (hv : G ∣ D) (hψ : ψ ≠ 1)
    (ho : Odd (Fintype.card F)) (ht : Data.bound k (H+δ) x₀ ≤ N) (hk : lossAt F N K)
    (h : Split L a b w) (hc : small h δ) (hf : (G*factor w).natDegree ≤ H+δ)
    (hcp : IsCoprime (factor w) D) (hd' : d = δ+D.natDegree+k)
    (ha : a ≠ 0) (hb : b ≠ 0) (ha' : a ∈ V F (d+1)) (hb' : b ∈ V F (d+1)) (μ ν : F[X]) :
    (Fintype.card F:ℝ)^(x₀-H)*((Fintype.card F:ℝ)^w.2.1.natDegree *
      |fieldGap L w G D s t (H+δ) δ H d μ ν a b|) ≤
      rate K N (Fintype.card F) H δ D.natDegree M₀ * loss L.S a k := by
  let o := (region hp hs hx he hd hg hv h hc hf).data
  have hm : Linked o h G D k d := ⟨⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,hd'.symm⟩
  have ht' : Data.bound k (o.H+o.δ) o.x ≤ N := ht
  have hh := point_linked hm hd hg hv hs hcp ho hψ ht' hk ha hb ha' hb' μ ν
  dsimp only [o,Ledger.Region.data] at hh
  exact hh

end Twist

end Atlas
end Central
end DswBreach.Switch
end
end

/- TwistBig -/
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

namespace Twist
variable {a₀ b₀ : F[X]} {W : F[X]}

open Shell
variable {x₀ M₀ : ℕ}

def twin (a b : F[X]) := scale (normalize a) b 0
def weight (S a b : F[X]) (k : ℕ) := loss S a k+twin a b

lemma twin_one (a b : F[X]) : 1 ≤ twin a b :=
  one_le_pow₀ (Nat.one_le_cast.mpr Fintype.card_pos)

lemma weight_nonneg (S a b : F[X]) (k : ℕ) : 0 ≤ weight S a b k :=
  by exact add_nonneg (zero_le_one.trans (loss_one ..)) (zero_le_one.trans (twin_one ..))

lemma weight_le (h : a ≠ 0) (ha : I ∣ a) (hb : I ∣ b) :
    (Fintype.card F:ℝ)^I.natDegree ≤ twin a b := by
  have hv : I ∣ common (normalize a) b 0 :=
    dvd_common.mpr ⟨(normalize_associated a).dvd_iff_dvd_right.mpr ha,hb,dvd_zero _⟩
  exact pow_le_pow_right₀ (Nat.one_le_cast.mpr Fintype.card_pos)
    (natDegree_le_of_dvd hv (common_monic (monic_normalize h) _ _).ne_zero)

lemma ambient_rate (hp : Ledger.Layout H δ (x₀-H) M₀) (F : Type) [Field F] [Fintype F] (K N r : ℕ) :
    (Fintype.card F:ℝ)^(x₀-H)*ambient (Fintype.card F) K H δ ≤
      rate K N (Fintype.card F) H δ r M₀ := by
  unfold ambient rate
  rw [mul_left_comm,← pow_add]
  have h1 : (K:ℝ)+K^3 ≤ cost K N := le_add_of_nonneg_left (by
    unfold oscCost mainCost factor₀;positivity)
  have h₂ := hp.spread
  exact mul_le_mul h1 (pow_le_pow_right₀ (Nat.one_le_cast.mpr Fintype.card_pos)
    (by omega)) (by positivity) (cost_nonneg (by positivity) (by positivity))

lemma peak_rate (hp : Ledger.Layout H δ (x₀-H) M₀) (ha : a ≠ 0) (A D I b : F[X]) (K N : ℕ) :
    (Fintype.card F:ℝ)^(x₀-H) * peak D I a b A K H δ ≤
      rate K N (Fintype.card F) H δ D.natDegree M₀ * twin a b := by
  let q := (Fintype.card F:ℝ)
  rw [peak]
  split
  next h =>
    apply le_trans _ (mul_le_mul_of_nonneg_right (ambient_rate hp F K N D.natDegree)
      (zero_le_one.trans (twin_one ..)))
    rw [ambient,mul_assoc,pow_add _ (2*H) I.natDegree,← mul_assoc _ (q^(2*H)) _]
    have hq : 1 ≤ q := Nat.one_le_cast.mpr Fintype.card_pos
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul (mul_le_mul (le_add_of_nonneg_right (by positivity))
      (pow_le_pow_right₀ hq (by omega)) (by positivity) (by positivity))
        (weight_le ha h.1 h.2.1) (by positivity) (by positivity)
  rw [mul_zero]
  exact mul_nonneg (rate_nonneg ..) (zero_le_one.trans (twin_one ..))

lemma point_large (hp : Ledger.Layout H δ (x₀-H) M₀) (hs : shapeAt L s t)
    (he : k+2*D.natDegree+1 = x₀)
    (hd : D.Monic) (hg : G.Monic) (ht : Data.bound k (H+δ) x₀ ≤ N) (hk : lossAt F N K)
    (h : Split L a b w) (hc : ¬ small h δ)
    (hcp : IsCoprime (factor w) D) (hd' : d = δ+D.natDegree+k)
    (ha : a ≠ 0) (ha' : a ∈ V F (d+1)) (hb' : b ∈ V F (d+1)) (μ ν : F[X]) :
    (Fintype.card F:ℝ)^(x₀-H)*((Fintype.card F:ℝ)^w.2.1.natDegree *
      |fieldGap L w G D s t (H+δ) δ H d μ ν a b|) ≤
      rate K N (Fintype.card F) H δ D.natDegree M₀ * weight L.S a b k := by
  have h1 := depth hs
  have h2 := normal_params he ht
  apply le_trans (mul_le_mul_of_nonneg_left (big_difference h hcp hs.1 hd hg hk
    (by omega) (H := H) (by omega) hc
    (fun x y => (value_degree hd hd' hs ha' hb' μ ν x y).trans (by omega))) (by positivity))
  rw [weight,mul_add,mul_add]
  exact add_le_add ((ambient_rate hp F K N D.natDegree).trans
    (le_mul_of_one_le_right (rate_nonneg ..) (loss_one ..))) (peak_rate hp ha ..)

end Twist

end Atlas
end Central
end DswBreach.Switch
end
end

/- TwistTotal -/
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

namespace Twist
variable {a₀ b₀ : F[X]} {W : F[X]}

open Shell
variable {x₀ M₀ : ℕ}

lemma point_gap (hp : Ledger.Layout H δ (x₀-H) M₀) (hs : shapeAt L s t)
    (hx : 1 ≤ x₀) (he : k+2*D.natDegree+1 = x₀) (hd : D.Monic)
    (hψ : ψ ≠ 1) (ho : Odd (Fintype.card F)) (ht : Data.bound k (H+δ) x₀ ≤ N)
    (hk : lossAt F N K) (hd' : d = δ+D.natDegree+k)
    (ha : a ≠ 0) (hb : b ≠ 0) (ha' : a ∈ V F (d+1)) (hb' : b ∈ V F (d+1))
    (μ ν : F[X]) (hw : w ∈ goodCuts D a b) (hG : G ∈ monicDivisors D) :
    (Fintype.card F:ℝ)^(x₀-H)*((Fintype.card F:ℝ)^w.2.1.natDegree *
      |fieldGap L w G D s t (H+δ) δ H d μ ν a b|) ≤
      rate K N (Fintype.card F) H δ D.natDegree M₀ * weight L.S a b k := by
  have h0 := mul_nonneg (rate_nonneg F K N H δ D.natDegree M₀) (weight_nonneg L.S a b k)
  obtain ⟨hg,hv⟩ := (mem_monicDivisors_iff hd.ne_zero).mp hG
  obtain ⟨h1,h2⟩ := mem_filter.mp hw
  by_cases h3 : Live L a b w
  · obtain ⟨h⟩ := split_exists ha hb h1 h3
    by_cases hc : small h δ
    · by_cases hf : (G*factor w).natDegree ≤ H+δ
      · apply le_trans (point_small hp hs hx he hd hg hv hψ ho ht hk h hc hf h2 hd' ha hb ha' hb' μ ν)
        exact mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (zero_le_one.trans (twin_one ..))) (rate_nonneg ..)
      simpa only [fieldGap,too_large h.im (not_le.mp hf),abs_zero,mul_zero] using h0
    exact point_large hp hs he hd hg ht hk h hc h2 hd' ha ha' hb' μ ν
  simpa only [fieldGap,not_active h3,abs_zero,mul_zero] using h0

lemma absolute {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h₁ : (monicDivisors a).card ≤ K) (h₂ : (monicDivisors b).card ≤ K)
    (h₃ : (monicDivisors D).card ≤ K) (f : Cut F → F[X] → ℝ)
    (hf : ∀ w ∈ goodCuts D a b, ∀ G ∈ monicDivisors D,
      A*((Fintype.card F:ℝ)^w.2.1.natDegree * |f w G|) ≤ B) :
    A*|∑ w ∈ goodCuts D a b, ∑ G ∈ monicDivisors D, price w * (moebius F G:ℝ)*f w G| ≤
      (K:ℝ)^4*B := by
  apply le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) ha)
  apply le_trans (mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => abs_sum_le_sum_abs ..) ha)
  simp only [mul_sum]
  rw [sum_comm]
  refine double_mass _ _ _ hb h₃ (layers_card h₁ h₂ D) fun G hG w hw => ?_
  apply le_trans _ (hf w hw G hG)
  apply mul_le_mul_of_nonneg_left _ ha
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  conv_rhs => rw [mul_pow,← pow_mul,mul_comm _ 2,sq_abs]
  exact price_sq w G _

theorem point_deviation (hp : Ledger.Layout H δ (x₀-H) M₀)
    (hx : 1 ≤ x₀) (he : k+2*r+1 = x₀) (hd : D.Monic) (hr : D.natDegree = r)
    (hψ : ψ ≠ 1) (ho : Odd (Fintype.card F)) (ht : Data.bound k (H+δ) x₀ ≤ N)
    (hk : lossAt F N K) (p : Frame W k) (h₀ : p ∈ frameOff W k)
    {u v : Tag F (δ+x₀) r} (hu : u ∈ testSet F (δ+x₀) r)
    (hv : v ∈ testSet F (δ+x₀) r) :
    (Fintype.card F:ℝ)^(x₀-H) * |deviation D (H+δ) δ H (δ+r+k) p u v| ≤
      (K:ℝ)^4*(rate K N (Fintype.card F) H δ r M₀ *
        weight (baseC p).val u.1.val v.1.val k) := by
  have hs : shapeAt (formAt p) p.1.1 p.1.2 := ⟨(mem_filter.mp h₀).2,base_shape p⟩
  have ha := (mem_filter.mp (mem_product.mp hu).1).2
  have hb := (mem_filter.mp (mem_product.mp hv).1).2
  obtain ⟨hm,hn,_,hn'⟩ := normal_params he ht
  have ha' := LT_mono hm.le u.1.property
  have hb' := LT_mono hm.le v.1.property
  have h₁ := (mem_lt_iff ha).mp ha'
  have h₂ := (mem_lt_iff hb).mp hb'
  rw [deviation_eq hd p u v ha hb]
  let f (w : Cut F) (G : F[X]) := fieldGap (formAt p) w G D p.1.1 p.1.2 (H+δ) δ H
    (δ+r+k) u.2.val v.2.val u.1.val v.1.val
  refine absolute (by positivity) (mul_nonneg (rate_nonneg ..) (weight_nonneg ..))
    (hk _ ha (by omega)) (hk _ hb (by omega)) (hk D hd.ne_zero (by omega)) f
    (fun w hw G hG => ?_)
  have hh := point_gap hp hs hx (by rwa [hr]) hd hψ ho ht hk
    (d := δ+r+k) (by rw [hr]) ha hb ha' hb' u.2.val v.2.val hw hG
  rw [hr] at hh
  exact hh

end Twist

end Atlas
end Central
end DswBreach.Switch
end
end

/- PreciseClass -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Cells
open DswBreach.Flags DswBreach.DualRows
variable {F : Type} [Field F]

open OddTwin OddTwin.Char3ReflectionEngine FruitG1.Cusp FruitG1.Dispersion
open FruitG1.LeftGram FruitG1.Selberg
variable {P Q D N a x y : F[X]} {k r z f H b : ℕ} {ψ : AddChar F ℂ}

variable {G B h μ ν u v : F[X]} {g : Mat F[X]} {m d n : ℕ} {s t : Fin k → F}


open FruitG1.Collapse
variable [Fintype F] {L : F[X]} {T : Finset F[X]} {K : ℕ}
variable {S : Finset (Location L k r d)}

lemma precise_classes {c : V F k} (h₀ : ∀ p ∈ S, baseC p.1 = c) (ht : ∀ P ∈ T, IsCoprime P D) (ha : a ≠ 0) (hb : B ≠ 0)
    (hs : ∀ p ∈ S, Special z T D a B p)
    (hc : ∀ p ∈ S, ∀ q ∈ S, baseC p.1 = baseC q.1)
    (he : ∀ p ∈ S, ∀ q ∈ S, firstFactor a p = firstFactor a q) :
    (S.image fun p => p.1.2.val 0 0-1).card ≤ Fintype.card F^(common (normalize c.val) a B).natDegree := by
  rcases S.eq_empty_or_nonempty with h|⟨q,hq⟩
  · simp [h]
  let N := normalize (baseC q.1).val
  let G := common N a B
  have hn : N.Monic := monic_normalize (hs q hq).1
  have hg : G ∈ divisors3 N a B := common_mem hn a B
  rw [← h₀ q hq]
  obtain ⟨hm,hh,_⟩ := div_monic_of_mem_monicDivisors hn (mem_filter.mp hg).1
  have hv := ((mem_divisors3 hn.ne_zero).mp hg).1
  have e := card_class hv hm (q.1.2.val 0 0-1)
  rw [hh] at e
  rw [← e]
  let f : F[X] → V F N.natDegree := fun x =>
    if h : x ∈ V F N.natDegree then ⟨x,h⟩ else 0
  have hf (p) (hp : p ∈ S) : (f (p.1.2.val 0 0-1)).val = p.1.2.val 0 0-1 := by
    have h := (link_degs (hs p hp).1 (hs p hp).left_rel).2
    have h' : p.1.2.val 0 0-1 ∈ V F N.natDegree := by
      unfold N
      rw [natDegree_normalize,← hc p hp q hq]
      exact h
    simp [f,h']
  refine card_le_card_of_injOn f ?_ ?_
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [hf p hp]
    exact dvd_sub_comm.mp (base_common (hs q hq) (hs p hp) ht ha hb
      (hc q hq p hp) (he q hq p hp))
  intro x hx y hy h
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
  exact (hf p hp).symm.trans ((congrArg Subtype.val h).trans (hf u hu))


lemma precise_fixed {c : V F k} (h₀ : ∀ p ∈ S, baseC p.1 = c) (ht : ∀ P ∈ T, IsCoprime P D) (hd : D.Monic) (hr : D.natDegree = r)
    (ha : a ≠ 0) (hb : B ≠ 0)
    (hs : ∀ p ∈ S, Special z T D a B p)
    (hc : ∀ p ∈ S, ∀ q ∈ S, baseC p.1 = baseC q.1)
    (he : ∀ p ∈ S, ∀ q ∈ S, firstFactor a p = firstFactor a q) :
    S.card ≤ Fintype.card F^(common (normalize c.val) a B).natDegree * Fintype.card F^(d-a.natDegree) := by
  apply le_trans _ (Nat.mul_le_mul_right _ (precise_classes h₀ ht ha hb hs hc he))
  refine fibre_count _ _ (fun p => p.1.2.val 0 0-1) _ (fun p hp => mem_image_of_mem _ hp) ?_
  intro x _
  refine a_fixed ht hd hr ha hb (fun p hp => hs p (mem_filter.mp hp).1) ?_ ?_ ?_
  · exact fun p hp q hq => hc p (mem_filter.mp hp).1 q (mem_filter.mp hq).1
  · exact fun p hp q hq => he p (mem_filter.mp hp).1 q (mem_filter.mp hq).1
  exact fun p hp q hq => sub_left_injective ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)


lemma precise_count {c : V F k} (h₀ : ∀ p ∈ S, baseC p.1 = c)
    (ht : ∀ P ∈ T, IsCoprime P D) (hd : D.Monic) (hr : D.natDegree = r)
    (ha : a ≠ 0) (hb : B ≠ 0)
    (hs : ∀ p ∈ S, Special z T D a B p)
    (hτ : (monicDivisors (target a B k)).card ≤ K) :
    S.card ≤ (K*Fintype.card F) *
      (Fintype.card F^(common (normalize c.val) a B).natDegree * Fintype.card F^(d-a.natDegree)) := by
  apply le_trans _ (Nat.mul_le_mul_right _ (factors_bound hτ))
  refine fibre_count _ _ (firstFactor a) _ (fun p hp => (hs p hp).first ha hb) ?_
  intro X₁ _
  have hc : ∀ p ∈ S.filter (fun p => firstFactor a p = X₁), baseC p.1 = c :=
    fun p hp => h₀ p (mem_filter.mp hp).1
  exact precise_fixed hc ht hd hr ha hb (fun p hp => hs p (mem_filter.mp hp).1)
    (fun p hp q hq => (hc p hp).trans (hc q hq).symm)
    (fun p hp q hq => (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)

end DswBreach.Cells
end
end

/- PreciseRows -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Cells
open DswBreach.Flags DswBreach.DualRows
variable {F : Type} [Field F]

open OddTwin OddTwin.Char3ReflectionEngine FruitG1.Cusp FruitG1.Dispersion
open FruitG1.LeftGram FruitG1.Selberg
variable {P Q D N a x y : F[X]} {k r z f H b : ℕ} {ψ : AddChar F ℂ}

variable {G B h μ ν u v : F[X]} {g : Mat F[X]} {m d n : ℕ} {s t : Fin k → F}


open FruitG1.Collapse
variable [Fintype F] {L : F[X]} {T : Finset F[X]} {K : ℕ}
variable {S : Finset (Location L k r d)}

open DswBreach.Switch DswBreach.Switch.Central DswBreach.Switch.Reciprocal
open DswBreach.Switch.Central.Atlas.Twist

def byC (L : F[X]) (c : V F k) :=
  (frameOff L k).filter (fun p => baseC p = c)

lemma mark_count (ht : ∀ P ∈ T, IsCoprime P D) (hd : D.Monic) (hr : D.natDegree = r)
    (ha : a ≠ 0) (hb : B ≠ 0) (c : V F k) (L : F[X]) (z d : ℕ)
    (hτ : (monicDivisors (target a B k)).card ≤ K) :
    (∑ p ∈ byC L c, ∑ u : V F r × V F r, (selected z d T D a B p u id).card) ≤
      (K*Fintype.card F) *
        (Fintype.card F^(common (normalize c.val) a B).natDegree * Fintype.card F^(d-a.natDegree)) := by
  rw [← sum_product']
  let S := ((byC L c) ×ˢ (univ : Finset (V F r × V F r))).sigma
    fun p => selected z d T D a B p.1 p.2 id
  let R := (exactOff z T D a B L k r d).filter fun p => baseC p.1 = c
  have he : S.card ≤ R.card := by
    refine card_le_card_of_injOn (fun p => loc p.1.1 p.1.2 p.2) ?_ ?_
    · intro p hp
      obtain ⟨h₁,h₂⟩ := mem_sigma.mp hp
      obtain ⟨h₀,h₃⟩ := mem_filter.mp (mem_product.mp h₁).1
      exact mem_filter.mpr ⟨active_special h₀ h₂,h₃⟩
    rintro ⟨⟨p,u⟩,v⟩ _ ⟨⟨q,x⟩,y⟩ _ h
    simp only [loc,Prod.mk.injEq] at h
    rw [h.1,h.2.1,h.2.2]
  unfold S at he
  rw [card_sigma] at he
  exact he.trans (precise_count (fun p hp => (mem_filter.mp hp).2) ht hd hr ha hb
    (fun _ hp => (mem_filter.mp (mem_filter.mp hp).1).2) hτ)

def toll (c a b : F[X]) (k : ℕ) :=
  Atlas.Twist.weight c a b k * scale (normalize c) a b

lemma mark_total (ht : ∀ P ∈ T, IsCoprime P D) (hd : D.Monic) (hr : D.natDegree = r)
    (ha : a ≠ 0) (hb : B ≠ 0) (L : F[X]) (z d : ℕ)
    (hτ : (monicDivisors (target a B k)).card ≤ K) :
    (∑ p ∈ frameOff L k, ∑ u : V F r × V F r, Atlas.Twist.weight (baseC p).val a B k *
      ((selected z d T D a B p u id).card:ℝ)) ≤
      (K:ℝ)*Fintype.card F*(Fintype.card F:ℝ)^(d-a.natDegree) *
        ∑ c ∈ frequencies F k, toll c.val a B k := by
  have hm (p) (hp : p ∈ frameOff L k) : baseC p ∈ frequencies F k :=
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2⟩
  rw [← sum_fiberwise_of_maps_to (g := baseC) hm,mul_sum]
  refine sum_le_sum fun c _ => ?_
  have h₀ (p) (hp : p ∈ byC L c) : baseC p = c := (mem_filter.mp hp).2
  have h₁ : (∑ p ∈ byC L c, ∑ u : V F r × V F r, ((selected z d T D a B p u id).card:ℝ)) ≤
      (K:ℝ)*Fintype.card F *
        (scale (normalize c.val) a B * (Fintype.card F:ℝ)^(d-a.natDegree)) := by
    unfold scale
    exact_mod_cast mark_count ht hd hr ha hb c L z d hτ
  apply le_trans _ ((mul_le_mul_of_nonneg_left h₁ (weight_nonneg c.val a B k)).trans
    (le_of_eq (by unfold toll;ring)))
  simp only [mul_sum]
  refine sum_le_sum fun p hp => sum_le_sum fun u _ => ?_
  rw [h₀ p hp]

end DswBreach.Cells
end
end

/- ScaleRows -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Cells
open DswBreach.Flags DswBreach.DualRows
variable {F : Type} [Field F]

open OddTwin OddTwin.Char3ReflectionEngine FruitG1.Cusp FruitG1.Dispersion
open FruitG1.LeftGram FruitG1.Selberg
variable {P Q D N a x y : F[X]} {k r z f H b : ℕ} {ψ : AddChar F ℂ}

variable {G B h μ ν u v : F[X]} {g : Mat F[X]} {m d n : ℕ} {s t : Fin k → F}


open FruitG1.Collapse
variable [Fintype F] {L : F[X]} {T : Finset F[X]} {K : ℕ}
variable {S : Finset (Location L k r d)}

open DswBreach.Switch DswBreach.Switch.Central DswBreach.Switch.Reciprocal
open DswBreach.Switch.Central.Atlas.Twist

open DswBreach.Switch.Spectrum

def average (q K : ℝ) (k : ℕ) := q^k * ((((k:ℝ)+1)*K)*q)

lemma average_pos (F : Type) [Field F] [Fintype F] (K k : ℕ) :
    0 ≤ average (Fintype.card F) K k := by unfold average;positivity

lemma normalize_sum (k : ℕ) (b : F[X]) :
    (∑ c ∈ frequencies F k, share (normalize c.val) b) ≤
      (∑ P ∈ through F k, share P b)*(Fintype.card F:ℝ) := by
  let T := through F k ×ˢ (univ : Finset F)
  let f (c : V F k) := (normalize c.val,c.val.leadingCoeff)
  have h1 : (frequencies F k).image f ⊆ T := by
    intro p hp
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨mem_through.mpr ⟨monic_normalize (mem_filter.mp hc).2,
      by dsimp [f];rw [natDegree_normalize];exact (freq_degree hc).le⟩,mem_univ _⟩
  have hf : Function.Injective f := by
    intro c d he
    obtain ⟨h₂,h₃⟩ := Prod.mk.inj he
    apply Subtype.ext
    rw [← leadingCoeff_mul_normalize c.val,← leadingCoeff_mul_normalize d.val,h₂,h₃]
  have hh := sum_le_sum_of_subset_of_nonneg (f := fun p : F[X] × F => share p.1 b)
    h1 (fun _ _ _ => share_nonneg ..)
  rw [sum_image hf.injOn] at hh
  apply le_trans hh
  unfold T
  rw [sum_product,sum_mul]
  refine sum_le_sum fun c _ => ?_
  change (∑ _ : F, share c b) ≤ _
  rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]

lemma loss_sum (hk : lossAt F n K) (ha : a ≠ 0) (hn : a.natDegree ≤ n) (k : ℕ) :
    (∑ c ∈ frequencies F k, loss c.val a k) ≤ average (Fintype.card F) K k := by
  have h1 (c : V F k) (hc : c ∈ frequencies F k) :
      loss c.val a k = (Fintype.card F:ℝ)^k * share (normalize c.val) a := by
    have he := share_cost (normalize c.val) a
    rw [natDegree_normalize] at he
    rw [loss,← he,mul_left_comm,← pow_add,Nat.sub_add_cancel (freq_degree hc).le,mul_comm]
  rw [sum_congr rfl h1,← mul_sum]
  exact mul_le_mul_of_nonneg_left ((normalize_sum k a).trans
    (mul_le_mul_of_nonneg_right (Shell.through_share hk ha hn k) (by positivity))) (by positivity)

lemma scale_left {c : F[X]} (hc : c ≠ 0) (a b : F[X]) :
    scale (normalize c) a b ≤ loss c a k := by
  have h := dvd_common.mp (dvd_refl (common (normalize c) a b))
  have hu : common (normalize c) a b ∣ common (normalize c) a 0 :=
    dvd_common.mpr ⟨h.1,h.2.1,dvd_zero _⟩
  have hq : (1:ℝ) ≤ Fintype.card F := Nat.one_le_cast.mpr Fintype.card_pos
  exact le_trans (pow_le_pow_right₀ hq
    (natDegree_le_of_dvd hu (common_monic (monic_normalize hc) a 0).ne_zero))
    (le_mul_of_one_le_left (scale_pos ..).le (one_le_pow₀ hq))

lemma scale_right (ha : a ≠ 0) (c b : F[X]) :
    scale (normalize c) a b ≤ twin a b := by
  have h := dvd_common.mp (dvd_refl (common (normalize c) a b))
  have hu : common (normalize c) a b ∣ junction a b := dvd_common.mpr
    ⟨(normalize_associated _).dvd_iff_dvd_right.mpr h.2.1,h.2.2,dvd_zero _⟩
  exact pow_le_pow_right₀ (Nat.one_le_cast.mpr Fintype.card_pos)
    (natDegree_le_of_dvd hu (junction_monic ha b).ne_zero)

lemma twin_loss (hb : B ≠ 0) (a : F[X]) (k : ℕ) : twin a B ≤ loss B a k := by
  obtain ⟨h1,h2,_⟩ := dvd_common.mp (dvd_refl (junction a B))
  have h : junction a B ∣ junction B a := dvd_common.mpr
    ⟨(normalize_associated _).dvd_iff_dvd_right.mpr h2,junction_left a B,dvd_zero _⟩
  have hq : (1:ℝ) ≤ Fintype.card F := Nat.one_le_cast.mpr Fintype.card_pos
  exact le_trans (pow_le_pow_right₀ hq (natDegree_le_of_dvd h (junction_monic hb a).ne_zero))
    (le_mul_of_one_le_left (scale_pos ..).le (one_le_pow₀ hq))


lemma toll_le {c : F[X]} (hc : c ≠ 0) (ha : a ≠ 0) (hb : B ≠ 0) (k m : ℕ) :
    toll c a B k ≤ 2 * loss c a k * loss B a m := by
  have hn := zero_le_one.trans (loss_one c a k)
  have hn' := zero_le_one.trans (twin_one a B)
  rw [toll,Atlas.Twist.weight,add_mul]
  calc
    _ ≤ loss c a k * loss B a m + loss B a m * loss c a k :=
      (add_le_add (mul_le_mul_of_nonneg_left ((scale_right ha c B).trans (twin_loss hb a m)) hn)
        (mul_le_mul (twin_loss hb a m) (scale_left hc a B)
          (scale_pos ..).le (zero_le_one.trans (loss_one ..))))
    _ = _ := by ring

lemma toll_sum (hk : lossAt F n K) (ha : a ≠ 0) (hn : a.natDegree ≤ n) (k m : ℕ) :
    (∑ b' ∈ frequencies F m, ∑ c ∈ frequencies F k, toll c.val a b'.val k) ≤
      2 * average (Fintype.card F) K k * average (Fintype.card F) K m := by
  calc
    _ ≤ ∑ b' ∈ frequencies F m, ∑ c ∈ frequencies F k, 2 * loss c.val a k * loss b'.val a m :=
      sum_le_sum fun b' hb => sum_le_sum fun c hc =>
        toll_le (mem_filter.mp hc).2 ha (mem_filter.mp hb).2 k m
    _ ≤ _ := by
      simp_rw [← sum_mul,← mul_sum]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (loss_sum hk ha hn k) (by norm_num))
        (loss_sum hk ha hn m) (sum_nonneg fun _ _ => zero_le_one.trans (loss_one ..))
        (mul_nonneg (by norm_num) (average_pos ..))

lemma height_sum (hk : lossAt F n K) (hm : d ≤ m) :
    (∑ a ∈ frequencies F m, (Fintype.card F:ℝ)^(d-a.val.natDegree)) ≤
      average (Fintype.card F) K m := by
  refine le_trans (sum_le_sum fun a _ => ?_)
    (loss_sum hk one_ne_zero (by simp) m)
  have hq : (1:ℝ) ≤ Fintype.card F := Nat.one_le_cast.mpr Fintype.card_pos
  exact le_trans (pow_le_pow_right₀ hq (Nat.sub_le_sub_right hm _))
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hq))

end DswBreach.Cells
end
end

/- WeightedRows -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Cells
open DswBreach.Flags DswBreach.DualRows
variable {F : Type} [Field F]

open OddTwin OddTwin.Char3ReflectionEngine FruitG1.Cusp FruitG1.Dispersion
open FruitG1.LeftGram FruitG1.Selberg
variable {P Q D N a x y : F[X]} {k r z f H b : ℕ} {ψ : AddChar F ℂ}

variable {G B h μ ν u v : F[X]} {g : Mat F[X]} {m d n : ℕ} {s t : Fin k → F}


open FruitG1.Collapse
variable [Fintype F] {L : F[X]} {T : Finset F[X]} {K : ℕ}
variable {S : Finset (Location L k r d)}

open DswBreach.Switch DswBreach.Switch.Central DswBreach.Switch.Reciprocal
open DswBreach.Switch.Central.Atlas.Twist

def markCharge (q K : ℝ) (m k : ℕ) :=
  K*q*average q K m*(2*average q K k*average q K m)

theorem weight_rows (ht : ∀ P ∈ T, IsCoprime P D) (hd : D.Monic) (hr : D.natDegree = r)
    (hm : b-r = d+1) (L : F[X]) (hτ : lossAt F (2*(d+k)) K) :
    overRows L k b r (fun p i j =>
      Atlas.Twist.weight (baseC p).val i.1.val j.1.val k * marked z d T D p i j) ≤
      markCharge (Fintype.card F) K (b-r) k := by
  unfold marked
  rw [sum_rows L k b r (fun a B p u => Atlas.Twist.weight (baseC p).val a B k *
    ((selected z d T D a B p u id).card:ℝ))]
  have hh (a : V F (b-r)) (ha : a ∈ frequencies F (b-r)) :
      a.val.natDegree ≤ d := by have := freq_degree ha;omega
  have hb (a : V F (b-r)) (ha : a ∈ frequencies F (b-r))
      (b' : V F (b-r)) (hb : b' ∈ frequencies F (b-r)) :=
    mark_total ht hd hr (mem_filter.mp ha).2 (mem_filter.mp hb).2 L z d
      (hτ _ (target_ne (mem_filter.mp ha).2 (mem_filter.mp hb).2 k)
        (target_limit (hh a ha) (hh b' hb) k))
  apply (sum_le_sum fun a ha => sum_le_sum (hb a ha)).trans
  simp_rw [← mul_sum]
  unfold markCharge
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (height_sum hτ (by omega : d ≤ b-r)) (by positivity))
    (mul_nonneg (mul_nonneg (by norm_num) (average_pos ..)) (average_pos ..)))
  rw [mul_sum,sum_mul]
  exact sum_le_sum fun a ha => mul_le_mul_of_nonneg_left
    (toll_sum hτ (mem_filter.mp ha).2 (by have := hh a ha;omega) k (b-r)) (by positivity)

end DswBreach.Cells
end
end

/- MixedBound -/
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


open Atlas.Twist
variable {W : F[X]}

def cross (D : F[X]) (z l H d K : ℕ) (p : Frame W k) (u v : Tag F m r) :=
  2*|deviation D z l H d p u v| *
    ((K:ℝ)*(Fintype.card F:ℝ)^(z+(H+H))*marked z d (free D z) D p u v)

def mulCost (q K N : ℝ) (H δ r M : ℕ) :=
  2*K^4*rate K N q H δ r M * (K*q^(H+δ+(H+H)))

lemma cross_bound (hp : Ledger.Layout H δ (x₀-H) M₀) (W : F[X])
    (hx : 1 ≤ x₀) (he : k+2*r+1 = x₀) (hd : D.Monic) (hr : D.natDegree = r)
    (hψ : ψ ≠ 1) (ho : Odd (Fintype.card F)) (ht : Data.bound k (H+δ) x₀ ≤ N)
    (hk : lossAt F N K) :
    (Fintype.card F:ℝ)^(x₀-H) *
      overRows W k (δ+x₀) r (cross D (H+δ) δ H (δ+r+k) K) ≤
      mulCost (Fintype.card F) K N H δ r M₀ *
        markCharge (Fintype.card F) K (δ+x₀-r) k := by
  have hl : lossAt F (2*(δ+r+k+k)) K :=
    fun _ hu hn => hk _ hu (by unfold Data.bound at ht;omega)
  have hm := (normal_params he ht).1
  have hn : 0 ≤ mulCost (Fintype.card F) K N H δ r M₀ :=
    mul_nonneg (mul_nonneg (by positivity) (rate_nonneg ..)) (by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (weight_rows (z := H+δ) (fun _ h => (free_spec (z := H+δ) h).2) hd hr hm W hl) hn)
  unfold overRows
  simp only [mul_sum]
  refine sum_le_sum fun p h₀ => sum_le_sum fun u hu => sum_le_sum fun v hv => ?_
  have hn' : 0 ≤ marked (H+δ) (δ+r+k) (free D (H+δ)) D p u v := by
    unfold marked
    positivity
  have hs := mul_le_mul_of_nonneg_right
    (point_deviation hp hx he hd hr hψ ho ht hk p h₀ hu hv)
    (show 0 ≤ 2*((K:ℝ)*(Fintype.card F:ℝ)^(H+δ+(H+H))*
      marked (H+δ) (δ+r+k) (free D (H+δ)) D p u v) by positivity)
  unfold cross mulCost
  exact le_trans (le_of_eq (by ring)) (hs.trans_eq (by ring))

def crossCoeff (q K N m k : ℝ) :=
  2*K^4*cost K N*K*(K*q*(((m+1)*K)*q)*(2*(((k+1)*K)*q)*(((m+1)*K)*q)))

lemma cross_power {q K N : ℝ} (hq : 1 ≤ q) (hk : 0 ≤ K) (hn : 0 ≤ N) (hr : r ≤ δ+x₀) (k M₀ : ℕ) :
    q^r * (mulCost q K N H δ r M₀ * markCharge q K (δ+x₀-r) k) ≤
      q^(x₀-H) * (crossCoeff q K N ((δ+x₀-r:ℕ):ℝ) k *
        q^(budget H δ x₀ M₀ k+r+4)) := by
  have he : r+(2*(H+δ)+2*r+M₀+4)+(H+δ+(H+H))+(δ+x₀-r)+k+(δ+x₀-r) ≤
      (x₀-H)+(budget H δ x₀ M₀ k+r+4) := by unfold budget;omega
  unfold mulCost rate markCharge average
  rw [show q^r * (2*K^4*(cost K N*q^(2*(H+δ)+2*r+M₀+4)) *
      (K*q^(H+δ+(H+H))) * (K*q*(q^(δ+x₀-r)*((((δ+x₀-r:ℕ):ℝ)+1)*K*q))*
        (2*(q^k*(((k:ℝ)+1)*K*q))*(q^(δ+x₀-r)*((((δ+x₀-r:ℕ):ℝ)+1)*K*q))))) =
      crossCoeff q K N ((δ+x₀-r:ℕ):ℝ) k *
        q^(r+(2*(H+δ)+2*r+M₀+4)+(H+δ+(H+H))+(δ+x₀-r)+k+(δ+x₀-r)) from by
      unfold crossCoeff; simp only [pow_add];ring]
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq he)
    (by have := cost_nonneg hk hn;have := zero_le_one.trans hq;unfold crossCoeff;positivity))
  rw [pow_add,mul_left_comm]


def crossTotal (W : F[X]) (K H δ x k r : ℕ) := ∑ D : M F r, overRows W k
  (δ+x) r (cross D.val (H+δ) δ H (δ+r+k) K)

theorem cross_estimate (hp : Ledger.Layout H δ (x₀-H) M₀) (W : F[X])
    (hx : 1 ≤ x₀) (he : k+2*r+1 = x₀) (hψ : ψ ≠ 1) (ho : Odd (Fintype.card F))
    (ht : Data.bound k (H+δ) x₀ ≤ N) (hk : lossAt F N K) :
    crossTotal W K H δ x₀ k r ≤ crossCoeff (Fintype.card F) K N ((δ+x₀-r:ℕ):ℝ) k *
      (Fintype.card F:ℝ)^(budget H δ x₀ M₀ k+r+4) := by
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card F:ℝ)^(x₀-H) by positivity)
  unfold crossTotal
  rw [mul_sum]
  apply le_trans (sum_le_card_nsmul _ _ _ fun D _ =>
    cross_bound hp W hx he D.property.1 D.property.2 hψ ho ht hk)
  rw [card_univ,card_M,nsmul_eq_mul,Nat.cast_pow]
  exact cross_power (Nat.one_le_cast.mpr Fintype.card_pos) (by positivity) (by positivity) (by omega : r ≤ δ+x₀) k M₀

end Shell
end Central
end DswBreach.Switch
end
end

/- GramTotal -/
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


open Atlas.Twist
variable {W : F[X]}

def billTotal (W : F[X]) (K H δ x k r : ℕ) := ∑ D : M F r, overRows W k
  (δ+x) r (DswBreach.Switch.bill D.val (H+δ) δ H (δ+r+k) K)

def billCoeff (q K N m r k : ℝ) := 2*squareCoeff K N r k+crossCoeff q K N m k

theorem bill_estimate (hp : Ledger.Layout H δ (x₀-H) M₀) (W : F[X])
    (hx : 1 ≤ x₀) (he : k+2*r+1 = x₀) (hψ : ψ ≠ 1) (ho : Odd (Fintype.card F))
    (ht : Data.bound k (H+δ) x₀ ≤ N) (hk : lossAt F N K) :
    billTotal W K H δ x₀ k r ≤ billCoeff (Fintype.card F) K N ((δ+x₀-r:ℕ):ℝ) r k *
      (Fintype.card F:ℝ)^(budget H δ x₀ M₀ k+r+6) := by
  have h : billTotal W K H δ x₀ k r =
      2*squareTotal W H δ x₀ k r + crossTotal W K H δ x₀ k r := by
    simp only [billTotal,squareTotal,crossTotal,overRows,DswBreach.Switch.bill,cross,sum_add_distrib,mul_sum]
  have hc := cost_nonneg (show (0:ℝ) ≤ K by positivity) (show (0:ℝ) ≤ N by positivity)
  rw [h,billCoeff,add_mul,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (square_estimate hp W hx he hψ ht hk) (by norm_num))
    ((cross_estimate hp W hx he hψ ho ht hk).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (Nat.one_le_cast.mpr Fintype.card_pos)
        (by omega)) (by unfold crossCoeff;positivity)))

def leftTotal (W : F[X]) (ψ : AddChar F ℂ) (H δ x k r : ℕ)
    (E₀ : M F r → Finset (F[X] × F[X])) :=
  ∑ D : M F r, ∑ p ∈ E₀ D,
    ‖leftGram (p.1*p.2*W) (effective ψ p.1 p.2 D.val (H+δ) H (δ+x) (2*(H+δ)+k))‖

def extraCoeff (K m : ℝ) := (27+17*m)*K^7

theorem left_reduce (hp : Ledger.Layout H δ (x₀-H) M₀) (W : F[X]) (hH : δ+x₀ ≤ 2*H+M₀)
    (hx : 1 ≤ x₀) (he : k+2*r+1 = x₀) (hψ : ψ ≠ 1) (hK : 1 ≤ K)
    (ht : Data.bound k (H+δ) x₀ ≤ N) (hk : lossAt F N K)
    (E₀ : M F r → Finset (F[X] × F[X]))
    (hE : ∀ D, E₀ D ⊆ free D.val (H+δ) ×ˢ free D.val (H+δ))
    (hc : ∀ D, ∀ p ∈ E₀ D, IsCoprime p.1 p.2) :
    ((Fintype.card F:ℝ)^r)^2 * leftTotal W ψ H δ x₀ k r E₀ ≤
      billTotal W K H δ x₀ k r + extraCoeff K ((δ+x₀-r:ℕ):ℝ) *
        (Fintype.card F:ℝ)^(budget H δ x₀ M₀ k+r+5) := by
  have hl : lossAt F (H+δ+2*(k+(H+δ+r+k-H+k))) K :=
    fun _ hu hn => hk _ hu (by unfold Data.bound at ht;omega)
  have hm := hp.spread
  have hh := hp.size
  let q : ℝ := Fintype.card F
  have hq : 0 < q := by unfold q;positivity
  have hz : (q^r)^2 ≠ 0 := by positivity
  unfold leftTotal
  rw [mul_sum]
  have ha (D : M F r) := gram_estimate (k := k) (M₀ := M₀) D.property.1 D.property.2
    (by omega : H ≤ H+δ) hK (by omega : r < δ+x₀)
    (by omega : 2*(H+δ)+k+2*r+1 = H+δ+H+(δ+x₀)) rfl hl W
    (by omega) (by omega) (by omega) hψ (E₀ D) (hE D) (hc D)
  have hb (D : M F r) := (mul_le_mul_of_nonneg_left (ha D) (sq_nonneg (q^r))).trans_eq
    (by rw [inv_pow];exact mul_inv_cancel_left₀ hz _ : _ =
      overRows W k (δ+x₀) r (DswBreach.Switch.bill D.val (H+δ) (H+δ-H) H (H+δ+r+k-H) K) +
        (27+17*((δ+x₀-r:ℕ):ℝ))*(K:ℝ)^7*q^(2*(H+δ)+(2*(H+δ)+k)+2*H+(δ+x₀)+5+M₀))
  apply le_trans (sum_le_sum fun D _ => hb D)
  rw [sum_add_distrib,sum_const,card_univ,card_M,nsmul_eq_mul,Nat.cast_pow,
    show H+δ-H = δ by omega,show H+δ+r+k-H = δ+r+k by omega]
  unfold billTotal extraCoeff
  apply add_le_add le_rfl
  change q^r * (_ * q^_) ≤ _ * q^_
  rw [mul_left_comm,← pow_add,show r+(2*(H+δ)+(2*(H+δ)+k)+2*H+(δ+x₀)+5+M₀) =
    budget H δ x₀ M₀ k+r+5 by unfold budget;omega]


def leftCoeff (q K N m r k : ℝ) := billCoeff q K N m r k + extraCoeff K m

theorem left_estimate (hp : Ledger.Layout H δ (x₀-H) M₀) (W : F[X]) (hH : δ+x₀ ≤ 2*H+M₀)
    (hx : 1 ≤ x₀) (he : k+2*r+1 = x₀) (hψ : ψ ≠ 1) (ho : Odd (Fintype.card F))
    (hK : 1 ≤ K) (ht : Data.bound k (H+δ) x₀ ≤ N) (hk : lossAt F N K)
    (E₀ : M F r → Finset (F[X] × F[X]))
    (hE : ∀ D, E₀ D ⊆ free D.val (H+δ) ×ˢ free D.val (H+δ))
    (hc : ∀ D, ∀ p ∈ E₀ D, IsCoprime p.1 p.2) :
    ((Fintype.card F:ℝ)^r)^2 * leftTotal W ψ H δ x₀ k r E₀ ≤
      leftCoeff (Fintype.card F) K N ((δ+x₀-r:ℕ):ℝ) r k *
        (Fintype.card F:ℝ)^(budget H δ x₀ M₀ k+r+6) := by
  apply (left_reduce hp W hH hx he hψ hK ht hk E₀ hE hc).trans
  rw [leftCoeff,add_mul]
  exact add_le_add (bill_estimate hp W hx he hψ ho ht hk)
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (Nat.one_le_cast.mpr Fintype.card_pos)
        (by omega)) (by unfold extraCoeff;positivity))

end Shell
end Central
end DswBreach.Switch
end
end
