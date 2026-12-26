import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z31Taper

section PartFusion
noncomputable section
namespace Shape
open MeasureTheory
open scoped Classical
variable {m n : ℕ} {S l z F y ε : ℝ} {b : Bool} {f g ψ : Wave} {P : PS}

def thetaA := 1/4 - 700*chip
def drain := 100*chip
def unitCost (y S : ℝ) := Real.exp (thetaA*y + feeExp*S)

lemma thetaA_pos : 0 < thetaA := by norm_num [thetaA,chip]
lemma drain_pos : 0 < drain := by norm_num [drain,chip]
lemma unitCost_pos (y S : ℝ) : 0 < unitCost y S := Real.exp_pos _

lemma Reads.lower (h : Reads b ε y l ψ) (hl : l ≤ z) : Reads b ε y z ψ :=
  ⟨h.int,fun x hx => h.match_at _ (hl.trans hx)⟩

lemma Reads.kill (h : Reads b ε y l ψ) (he : 0 ≤ ε) (hy : y < z)
    (hl : l ≤ z) {v : ℝ} (hf : Supp z v f) : act f ψ = 0 := by
  obtain ⟨C,hf⟩ := hf
  have hh := hf.test ψ h.int 0 le_rfl fun x hu _ => by
    rw [h.match_at _ (hl.trans hu),soft_small b he (by linarith : y-x < 0),Complex.ofReal_zero,norm_zero]
  rwa [mul_zero,norm_le_zero_iff] at hh

lemma Head.fused_supp (h : Head m f) (q : Cloud P) (n : ℕ) :
    Supp ↑(m+n:ℕ) (top (m+n)) (f*PowerSeries.coeff n P) := by
  rw [top_add,Nat.cast_add];exact h.supp.mul (q.mass n).supp

lemma Head.direct (h : Head m f) (q : Cloud P) (n : ℕ)
    (hr : Reads b (veil S) y ↑(m+n:ℕ) ψ) (hf : 0 ≤ F) (hy : y ≤ ↑(m+n:ℕ)+F) (hs : 0 ≤ S) :
    ‖act (f*PowerSeries.coeff n P) ψ‖ ≤
      costT * Real.exp (leftRate*m+mRate*n+tailRate*F+feeExp*S) := by
  rw [mul_comm,act_assoc]
  obtain ⟨C,hc⟩ := h.supp
  calc
    _ ≤ 3*Real.exp (mRate*n)*strength m F := by
      apply (q.mass n).test _ (hc.integrable hr.int) _ (strength_pos _ _).le
      intro u hu hv
      rw [←act_assoc,mul_comm,act_assoc]
      rw [Nat.cast_add] at hy
      exact h.check (hr.displace (by rw [Nat.cast_add];linarith)) (veil_pos _).le hf (by linarith)
    _ = 30000 * Real.exp (leftRate*m+mRate*n+tailRate*F) := by
      rw [strength,Real.exp_add,Real.exp_add,Real.exp_add];ring
    _ ≤ _ := mul_le_mul costT_big
      (Real.exp_le_exp.mpr (le_add_of_nonneg_right (mul_nonneg fee_pos.le hs)))
      (Real.exp_pos _).le costT_pos.le

lemma price_mix (m n : ℕ) (hf : 0 ≤ F) :
    min (leftRate*m+mRate*n+tailRate*F+feeExp*S)
      (edgeRate*m+sRate*n+2*F+feeExp*S) ≤
    thetaA*(↑(m+n:ℕ)+F)+feeExp*S-drain*↑(m+n:ℕ) := by
  have ha := min_le_left (leftRate*m+mRate*n+tailRate*F+feeExp*S)
    (edgeRate*m+sRate*n+2*F+feeExp*S)
  have hb := min_le_right (leftRate*m+mRate*n+tailRate*F+feeExp*S)
    (edgeRate*m+sRate*n+2*F+feeExp*S)
  generalize min (leftRate*m+mRate*n+tailRate*F+feeExp*S)
    (edgeRate*m+sRate*n+2*F+feeExp*S) = w at *
  unfold leftRate mRate tailRate chip fat at ha
  unfold edgeRate sRate dust at hb
  rw [thetaA,drain,chip,Nat.cast_add]
  linarith only [ha,hb,hf,Nat.cast_nonneg (α:=ℝ) m,Nat.cast_nonneg (α:=ℝ) n]

theorem Head.fusion (h : Head m f) (q : Cloud P) (n : ℕ)
    (hr : Reads b (veil S) y 0 ψ) (hs : 0 ≤ S) :
    ‖act (f*PowerSeries.coeff n P) ψ‖ ≤
      costT * unitCost y S * disc drain ^ (m+n) := by
  have hc := h.fused_supp q n
  have hl : (0:ℝ) ≤ ↑(m+n:ℕ) := by positivity
  rcases lt_or_ge y ↑(m+n:ℕ) with hy|hy
  · rw [hr.kill (veil_pos _).le hy hl hc,norm_zero]
    exact mul_nonneg (mul_pos costT_pos (unitCost_pos ..)).le (pow_nonneg (disc_pos _).le _)
  let F := y - ↑(m+n:ℕ)
  have hf : 0 ≤ F := sub_nonneg.mpr hy
  have he : y = ↑(m+n:ℕ)+F := by unfold F;ring
  have hd := h.direct q n (hr.lower hl) hf he.le hs
  have hv := h.freq_action q n hs hf he.le b
  rw [←(hr.lower hl).eq_action (sample_reads b (veil_pos S) (veil_one hs) he.le) hc] at hv
  have hz := price_mix (S:=S) m n hf
  rw [←he] at hz
  unfold unitCost disc
  rw [←Real.exp_nat_mul,mul_assoc,←Real.exp_add,mul_comm (↑(m+n:ℕ)) (-drain),neg_mul,←sub_eq_add_neg]
  rcases min_le_iff.mp hz with h1|h2
  · exact hd.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) costT_pos.le)
  exact hv.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) costT_pos.le)
end Shape
end
end PartFusion

section PartClip
noncomputable section
namespace Shape
open Finset PowerSeries MeasureTheory
open scoped Classical
variable {M m : ℕ} {P Q : PS} {ψ f : Wave}

def clip (M : ℕ) (P : PS) := ∑ n ∈ range (M+1), PowerSeries.coeff n P
def probePS (M : ℕ) (P : PS) (ψ : Wave) := act (clip M P) ψ

lemma clip_mul (M : ℕ) (P Q : PS) :
    clip M (P*Q) = ∑ i ∈ range (M+1), PowerSeries.coeff i P * clip (M-i) Q := by
  have hd : (↑(range (M+1)) : Set ℕ).PairwiseDisjoint (antidiagonal : ℕ → Finset (ℕ × ℕ)) := by
    intro i _ j _ h
    rw [Function.onFun,disjoint_left]
    intro p h1 h2
    exact h ((HasAntidiagonal.mem_antidiagonal.mp h1).symm.trans (HasAntidiagonal.mem_antidiagonal.mp h2))
  have he : (range (M+1)).biUnion antidiagonal =
      ((range (M+1)) ×ˢ range (M+1)).filter (fun p : ℕ × ℕ => p.1+p.2 ≤ M) := by
    ext p
    simp only [mem_biUnion,mem_range,HasAntidiagonal.mem_antidiagonal,mem_filter,mem_product]
    constructor
    · rintro ⟨n,hn,he⟩;omega
    · intro h;exact ⟨_,by omega,rfl⟩
  unfold clip
  simp_rw [coeff_mul]
  rw [←sum_biUnion hd,he,sum_filter,sum_product]
  refine sum_congr rfl fun i hi => ?_
  rw [←sum_filter,mul_sum]
  have hh : (range (M+1)).filter (fun j => i+j ≤ M) = range (M-i+1) := by
    ext j;rw [mem_filter,mem_range,mem_range];have := mem_range.mp hi;omega
  rw [hh]

lemma top_mono {m n : ℕ} (hm : m ≤ n) : top m ≤ top n := by
  have hu := dust_pos;unfold top;gcongr

lemma Covered.clip (h : Covered P) (M : ℕ) : Supp 0 (top M) (clip M P) := by
  apply Supp.sum
  exact fun n hn => (h n).mono (by positivity) (top_mono (Nat.le_of_lt_succ (mem_range.mp hn)))

lemma clip_add (M : ℕ) (P Q : PS) : clip M (P+Q) = clip M P + clip M Q := by
  simp [clip,sum_add_distrib]
lemma clip_sub (M : ℕ) (P Q : PS) : clip M (P-Q) = clip M P - clip M Q := by
  simp [clip,sum_sub_distrib]
@[simp] lemma clip_zero (M : ℕ) : clip M 0 = 0 := by simp [clip]
@[simp] lemma clip_one (M : ℕ) : clip M 1 = 1 := by
  rw [clip,sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos _))]
  · simp
  · intro n hn he;rw [coeff_one,ite_eq_right he]
lemma clip_mon (M m : ℕ) (f : Wave) :
    clip M (mon m f) = if m ≤ M then f else 0 := by
  simp [clip,read_mon,Nat.lt_succ_iff]
lemma clip_mon_mul (hm : m ≤ M) (f : Wave) (P : PS) :
    clip M (mon m f*P) = f*clip (M-m) P := by
  rw [clip_mul,sum_eq_single_of_mem m (mem_range.mpr (Nat.lt_succ_of_le hm))]
  · rw [read_mon,ite_eq_left rfl]
  · intro i _ hi;rw [read_mon,ite_eq_right hi,zero_mul]

lemma act_add {l h L H : ℝ} {g : Wave} (hf : Supp l h f) (hg : Supp L H g)
    (hp : Integrable ψ) : act (f+g) ψ = act f ψ + act g ψ := by
  obtain ⟨_,hf⟩ := hf;obtain ⟨_,hg⟩ := hg
  simp only [act,Pi.add_apply,add_mul]
  exact integral_add (hf.integrable hp) (hg.integrable hp)

lemma probePS_mul (M : ℕ) (hp : Covered P) (hq : Covered Q) (hi : Integrable ψ) :
    probePS M (P*Q) ψ =
      ∑ i ∈ range (M+1), act (PowerSeries.coeff i P * clip (M-i) Q) ψ := by
  rw [probePS,clip_mul]
  exact act_sum _ _ (fun i _ => ⟨_,_,(hp i).mul (hq.clip _)⟩) hi

lemma act_clip {l h : ℝ} (M : ℕ) (hf : Supp l h f) (hq : Covered Q) (hi : Integrable ψ) :
    act (f*clip M Q) ψ = ∑ i ∈ range (M+1), act (f * PowerSeries.coeff i Q) ψ := by
  rw [clip,mul_sum]
  exact act_sum _ _ (fun i _ => ⟨_,_,hf.mul (hq _)⟩) hi

end Shape
end
end PartClip

section PartAccurate
noncomputable section
namespace Shape
open Finset PowerSeries MeasureTheory
open scoped Classical

structure Accurate (C : ℝ) (P : PS) : Prop where
  nn : 0 ≤ C
  covered : Covered P
  bound : ∀ {S y : ℝ} {b : Bool} {ψ : Wave}, Reads b (veil S) y 0 ψ → 0 ≤ S →
    ∀ M : ℕ, ‖probePS M P ψ‖ ≤ C * unitCost y S

structure Limited (a C : ℝ) (P : PS) : Prop where
  covered : Covered P
  bound : ∀ M, gn M a P ≤ C

variable {P Q : PS} {a C D : ℝ} {M m : ℕ} {f : Wave}

namespace Limited
lemma nn (h : Limited a C P) : 0 ≤ C := (gn_nn 0 a P).trans (h.bound 0)
lemma mono (h : Limited a C P) (hh : C ≤ D) : Limited a D P :=
  ⟨h.covered,fun M => (h.bound M).trans hh⟩
lemma one (a : ℝ) : Limited a 1 1 := ⟨Covered.one,fun _ => gn_one ..⟩
lemma zero (a : ℝ) : Limited a 0 0 := ⟨Covered.zero,by simp⟩
lemma add (h : Limited a C P) (g : Limited a D Q) : Limited a (C+D) (P+Q) :=
  ⟨h.covered.add g.covered,fun M => (gn_add M a h.covered g.covered).trans
    (add_le_add (h.bound M) (g.bound M))⟩
lemma neg (h : Limited a C P) : Limited a C (-P) :=
  ⟨h.covered.neg,fun M => (gn_neg M a h.covered).trans (h.bound M)⟩
lemma sub (h : Limited a C P) (g : Limited a D Q) : Limited a (C+D) (P-Q) := by
  rw [sub_eq_add_neg];exact h.add g.neg
lemma mul (h : Limited a C P) (g : Limited a D Q) : Limited a (C*D) (P*Q) :=
  ⟨h.covered.mul g.covered,fun M => (gn_mul M a h.covered g.covered).trans
    (mul_le_mul (h.bound M) (g.bound M) (gn_nn ..) h.nn)⟩
lemma mon (a : ℝ) (h : Encl m (top m) C f) : Limited a (disc a^m * C) (mon m f) :=
  ⟨Covered.mon h.supp,fun M => gn_mon M a h⟩
lemma ex (h : Limited a C P) (hz : constantCoeff P = 0) : Limited a (Real.exp C) (ex P) :=
  ⟨h.covered.ex hz,fun M => (gn_ex M a h.covered hz).trans (Real.exp_le_exp.mpr (h.bound M))⟩
lemma lg (h : Limited a C P) (hz : constantCoeff P = 0) (hh : C ≤ 1/2) :
    Limited a (2*C) (lg P) :=
  ⟨h.covered.lg hz,fun M => (gn_lg h.covered hz ((h.bound M).trans hh)).trans
    (mul_le_mul_of_nonneg_left (h.bound M) (by norm_num))⟩
lemma sum {ι : Type} (s : Finset ι) (p : ι → PS) (b : ι → ℝ)
    (h : ∀ i ∈ s, Limited a (b i) (p i)) : Limited a (∑ i ∈ s, b i) (∑ i ∈ s, p i) :=
  ⟨Covered.sum _ _ fun i hi => (h i hi).covered,fun M =>
    (gn_sum M a s p fun i hi => (h i hi).covered).trans (sum_le_sum fun i hi => (h i hi).bound M)⟩
lemma prod {ι : Type} (s : Finset ι) (p : ι → PS) (b : ι → ℝ)
    (h : ∀ i ∈ s, Limited a (b i) (p i)) : Limited a (∏ i ∈ s, b i) (∏ i ∈ s, p i) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,prod_empty];exact one _
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))
end Limited

namespace Accurate
lemma mono (h : Accurate C P) (hh : C ≤ D) : Accurate D P :=
  ⟨h.nn.trans hh,h.covered,fun hr hs M => (h.bound hr hs M).trans
    (mul_le_mul_of_nonneg_right hh (unitCost_pos ..).le)⟩
lemma add (h : Accurate C P) (g : Accurate D Q) : Accurate (C+D) (P+Q) where
  nn := add_nonneg h.nn g.nn
  covered := h.covered.add g.covered
  bound := by
    intro S y b ψ hr hs M
    rw [probePS,clip_add,act_add (h.covered.clip _) (g.covered.clip _) hr.int,add_mul]
    exact (norm_add_le ..).trans (add_le_add (h.bound hr hs M) (g.bound hr hs M))

lemma shift (h : Accurate C P) {B : ℝ} (hv : Encl m (top m) B f)
    {b : Bool} {S y : ℝ} {ψ : Wave} (hr : Reads b (veil S) y 0 ψ) (hs : 0 ≤ S) (M : ℕ) :
    ‖act (f*clip M P) ψ‖ ≤ (disc thetaA^m * B) * (C*unitCost y S) := by
  have hc := h.nn
  have hd := disc_pos thetaA
  have hu := unitCost_pos y S
  rw [act_assoc,mul_comm (disc thetaA ^ m),mul_assoc B]
  obtain ⟨_,hp⟩ := h.covered.clip M
  apply hv.test _ (hp.integrable hr.int) _ (by positivity)
  intro x hx _
  rw [←act_assoc,mul_comm,act_assoc]
  have hh := h.bound (hr.displace (u:=0) (z:=x) (by linarith [Nat.cast_nonneg (α:=ℝ) m])) hs M
  apply hh.trans
  rw [mul_left_comm (disc thetaA^m),unitCost,unitCost,disc,←Real.exp_nat_mul,←Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hc
  rw [Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left hx thetaA_pos.le]

lemma mul (h : Accurate C P) (g : Limited thetaA D Q) : Accurate (D*C) (Q*P) where
  nn := mul_nonneg g.nn h.nn
  covered := g.covered.mul h.covered
  bound := by
    intro S y b ψ hr hs M
    rw [probePS_mul M g.covered h.covered hr.int]
    apply (norm_sum_le ..).trans
    apply (sum_le_sum fun i _ => h.shift (g.covered.encl i) hr hs (M-i)).trans
    rw [←sum_mul,mul_assoc D]
    exact mul_le_mul_of_nonneg_right (g.bound M) (mul_nonneg h.nn (unitCost_pos ..).le)
end Accurate
end Shape
end
end PartAccurate
