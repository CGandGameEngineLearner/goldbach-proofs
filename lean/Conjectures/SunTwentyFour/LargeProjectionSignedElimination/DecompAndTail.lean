import Mathlib
import Conjectures.SunTwentyFour.FixedNLargeSquarePartElimination
import Conjectures.SunTwentyFour.LargeProjectionSignedElimination.EulerConvolution

/-! Splitting the squarefree divisor and estimating the two ranges.
The counts and moment estimates used here are those of SunD. -/

noncomputable section
open Finset SunD
open scoped ArithmeticFunction.Moebius

namespace SunLargeProj

abbrev RliftNat := SunD.unpack

lemma Rlift_eq (d r N : ℕ) (x : Pt) : RliftNat d r N x = (fib d r N x).card := by
  unfold RliftNat unpack fib sol
  rw [filter_filter]
  congr 1
  ext p
  simp only [mem_filter, red, Prod.mk.injEq]
  tauto

lemma Rlift_mul_coprime {m v r N : ℕ} (hm : 0 < m) (hv : 0 < v)
    (hc : m.Coprime v) (hr : r ∣ m) (x : Pt) :
    RliftNat (m*v) r N x = RliftNat m r N x * rhoCount v N := by
  rw [Rlift_eq, Rlift_eq]
  change _ = _ * (sol v N).card
  rw [← card_product]
  refine card_bij (fun z _ => (red m z, red v z)) ?_ ?_ ?_
  · intro z hz
    obtain ⟨ha,hb⟩ := mem_fib.mp hz
    exact mem_product.mpr ⟨mem_fib.mpr ⟨red_sol hm (dvd_mul_right _ _) ha,
      (red_red hr z).trans hb⟩, red_sol hv (dvd_mul_left _ _) ha⟩
  · intro z hz w hw he
    have h1 := (mem_sol.mp (mem_fib.mp hz).1).1
    have h2 := (mem_sol.mp (mem_fib.mp hw).1).1
    have ha : red m z = red m w := congrArg Prod.fst he
    have hb : red v z = red v w := congrArg Prod.snd he
    exact Prod.ext
      (((Nat.modEq_and_modEq_iff_modEq_mul hc).mp
        ⟨congrArg Prod.fst ha, congrArg Prod.fst hb⟩).eq_of_lt_of_lt h1.1 h2.1)
      (((Nat.modEq_and_modEq_iff_modEq_mul hc).mp
        ⟨congrArg Prod.snd ha, congrArg Prod.snd hb⟩).eq_of_lt_of_lt h1.2 h2.2)
  · rintro ⟨a,b⟩ hab
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨hs,hx⟩ := mem_fib.mp ha
    have hcrt (i j : ℕ) : ∃ k, k < m*v ∧ k ≡ i [MOD m] ∧ k ≡ j [MOD v] := by
      let c := Nat.chineseRemainder hc i j
      have h := Nat.mod_modEq c.val (m*v)
      exact ⟨_, Nat.mod_lt _ (Nat.mul_pos hm hv),
        (h.of_dvd (dvd_mul_right _ _)).trans c.property.1,
        (h.of_dvd (dvd_mul_left _ _)).trans c.property.2⟩
    obtain ⟨i,hi,him,hiv⟩ := hcrt a.1 b.1
    obtain ⟨j,hj,hjm,hjv⟩ := hcrt a.2 b.2
    have he : red m (i,j) = a := (show red m (i,j) = red m a from
      Prod.ext him hjm).trans (red_id hs)
    have hf : red v (i,j) = b := (show red v (i,j) = red v b from
      Prod.ext hiv hjv).trans (red_id hb)
    refine ⟨(i,j), mem_fib.mpr ⟨mem_sol.mpr ⟨⟨hi,hj⟩,?_⟩,?_⟩, Prod.ext he hf⟩
    · exact (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
        ⟨(F0Nat_modEq_congr him hjm).trans (mem_sol.mp hs).2,
         (F0Nat_modEq_congr hiv hjv).trans (mem_sol.mp hb).2⟩
    · rw [← red_red hr, he, hx]

def signed (B : Finset Pt) (N : ℕ) (w : Pt → ℝ) (m s : ℕ) : ℝ :=
  (chi4Int m : ℝ) * ((μ s : ℤ) : ℝ) * (act B N w m s - expct B N w m)

def Good (m v : ℕ) : Prop := v ≠ 0 ∧ v.Coprime (m * LConst) ∧ Squarefree v

instance (m v : ℕ) : Decidable (Good m v) := by unfold Good; infer_instance

lemma signed_mul (B : Finset Pt) (N : ℕ) (w : Pt → ℝ) {m s v : ℕ}
    (hm : 0 < m) (hs : s ∣ m) (hv : Good m v) :
    signed B N w (m*v) (s*v) = signed B N w m s * (hFun m N v / v) := by
  have hvm : v.Coprime m := hv.2.1.coprime_mul_right_right
  have hp := Nat.pos_of_ne_zero hv.1
  have hA : act B N w (m*v) (s*v) = act B N w m s * density N v := by
    unfold act
    rw [sum_mul]
    refine sum_congr rfl fun z _ => ?_
    have h := Rlift_mul_coprime (N := N) hm hp hvm.symm (Nat.div_dvd_of_dvd hs) z
    rw [Rlift_eq, Rlift_eq] at h
    unfold term density
    rw [Nat.mul_div_mul_right _ _ hp, h]
    change _ = _ * ((rhoCount v N : ℝ) / (v : ℝ)^2)
    push_cast
    simp only [mul_pow, div_eq_mul_inv, mul_inv_rev]
    ring
  have hZ : expct B N w (m*v) = expct B N w m * density N v := by
    unfold expct density
    change (rhoCount (m*v) N : ℝ) / ((↑(m*v) : ℝ)^2) * _ =
      ((rhoCount m N : ℝ) / (m : ℝ)^2 * _) * ((rhoCount v N : ℝ) / (v : ℝ)^2)
    rw [rhoCount_mul_coprime hvm.symm]
    push_cast
    simp only [mul_pow, div_eq_mul_inv, mul_inv_rev]
    ring
  unfold signed hFun
  rw [ite_eq_left (show v ≠ 0 ∧ v.Coprime (m * LConst) ∧ Squarefree v from hv), hA, hZ,
    chi4Int_mul, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
      (hvm.of_dvd_right hs).symm]
  change _ = _ * (_ * _ * ((rhoCount v N : ℝ) / (v : ℝ)) / (v : ℝ))
  have he : density N v = (rhoCount v N : ℝ) / (v : ℝ)^2 := rfl
  rw [he]
  push_cast
  ring

abbrev Pair := Σ _ : ℕ, ℕ
abbrev Triple := Σ _ : Pair, ℕ

def mods (a b : ℕ) := (Icc a b).filter fun d => d.Coprime LConst
def choices (G : ℝ) (d : ℕ) := (d.divisors.filter Squarefree).filter fun g : ℕ => G ≤ (g : ℝ)
def squares (m : ℕ) := (m.divisors.filter Squarefree).filter fun s => s^2 ∣ m
def pairs (X : ℕ) : Finset Pair := (mods 1 X).sigma squares

def lo (a : ℕ) (G : ℝ) (p : Pair) : ℕ :=
  max 1 (max ((a + p.1 - 1) / p.1) ⌈G / (p.2 : ℝ)⌉₊)
def spanV (a b : ℕ) (G : ℝ) (p : Pair) := Icc (lo a G p) (b / p.1)
def vals (a b : ℕ) (G : ℝ) (p : Pair) :=
  (spanV a b G p).filter (Good p.1)
def splitDG (i : Pair) : Triple :=
  let r := i.1 / i.2
  let s := r.gcd i.2
  ⟨⟨r*s,s⟩, i.2/s⟩
def joinMSV (j : Triple) : Pair := ⟨j.1.1*j.2,j.1.2*j.2⟩

lemma mem_pairs {m s X : ℕ} :
    (⟨m,s⟩ : Pair) ∈ pairs X ↔
      (1 ≤ m ∧ m ≤ X) ∧ m.Coprime LConst ∧ s ∣ m ∧ Squarefree s ∧ s^2 ∣ m := by
  simp only [pairs, mods, squares, mem_sigma, mem_filter, mem_Icc, Nat.mem_divisors]
  constructor
  · exact fun ⟨⟨h,c⟩,⟨⟨d,_⟩,f⟩,e⟩ => ⟨h,c,d,f,e⟩
  · exact fun ⟨h,c,d,f,e⟩ => ⟨⟨h,c⟩,⟨⟨d,Nat.ne_of_gt h.1⟩,f⟩,e⟩

lemma mem_vals {a b m s v : ℕ} {G : ℝ} (hm : 0 < m) (hs : 0 < s) :
    v ∈ vals a b G ⟨m,s⟩ ↔
      (a ≤ m*v ∧ m*v ≤ b) ∧ G ≤ ((s*v : ℕ) : ℝ) ∧ Good m v := by
  have he : (a+m-1)/m ≤ v ↔ a ≤ m*v := by
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hm, Nat.succ_mul, Nat.mul_comm v m]
    omega
  simp only [vals, spanV, lo, mem_filter, mem_Icc, max_le_iff, he, Nat.ceil_le,
    div_le_iff₀ (show (0:ℝ) < s by exact_mod_cast hs), Nat.le_div_iff_mul_le hm,
    Nat.mul_comm v m, Nat.cast_mul, mul_comm (v:ℝ) (s:ℝ)]
  constructor
  · rintro ⟨⟨⟨_,ha,hg⟩,hb⟩,hv⟩
    exact ⟨⟨ha,hb⟩,hg,hv⟩
  · rintro ⟨⟨ha,hb⟩,hg,hv⟩
    exact ⟨⟨⟨Nat.pos_of_ne_zero hv.1,ha,hg⟩,hb⟩,hv⟩

lemma split_spec {d g : ℕ} (hd : 0 < d) (hc : d.Coprime LConst)
    (hg : g ∣ d) (hf : Squarefree g) :
    let j := splitDG ⟨d,g⟩
    joinMSV j = ⟨d,g⟩ ∧ j.1 ∈ pairs d ∧ Good j.1.1 j.2 := by
  let r := d/g
  let s := r.gcd g
  let v := g/s
  have hr : r*g = d := Nat.div_mul_cancel hg
  have hsr : s ∣ r := Nat.gcd_dvd_left _ _
  have hsg : s ∣ g := Nat.gcd_dvd_right _ _
  have hsv : s*v = g := Nat.mul_div_cancel' hsg
  have hm : r*s*v = d := by rw [mul_assoc, hsv, hr]
  have hmd : r*s ∣ d := ⟨v,hm.symm⟩
  have hsq := Nat.squarefree_mul_iff.mp (show Squarefree (s*v) by rwa [hsv])
  have hvr : v.Coprime r := by
    unfold v s
    rw [Nat.gcd_comm]
    exact Nat.coprime_div_gcd_of_squarefree hf
  refine ⟨Sigma.ext hm (heq_of_eq hsv), mem_pairs.mpr
    ⟨⟨Nat.pos_of_dvd_of_pos hmd hd, Nat.le_of_dvd hd hmd⟩,hc.of_dvd_left hmd,
     dvd_mul_left _ _,hsq.2.1,?_⟩, hsq.2.2.ne_zero,
    (hvr.mul_right hsq.1.symm).mul_right
      (hc.of_dvd_left ((show v ∣ g from ⟨s,by rw [mul_comm, hsv]⟩).trans hg)),hsq.2.2⟩
  rw [sq]
  exact Nat.mul_dvd_mul hsr dvd_rfl

lemma square_div {m s : ℕ} (hs : Squarefree s) (h2 : s^2 ∣ m) : s ∣ m/s := by
  obtain ⟨k,hk⟩ := h2
  rw [hk, sq, mul_assoc, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hs.ne_zero)]
  exact dvd_mul_right _ _

lemma join_spec {X m s v : ℕ} (h : (⟨m,s⟩ : Pair) ∈ pairs X) (hv : Good m v) :
    splitDG (joinMSV ⟨⟨m,s⟩,v⟩) = ⟨⟨m,s⟩,v⟩ := by
  obtain ⟨_,_,hd,hs,h2⟩ := mem_pairs.mp h
  have hg : Nat.gcd (m/s) (s*v) = s := by
    rw [Nat.gcd_comm, Nat.mul_comm s v]
    exact Nat.gcd_mul_of_coprime_of_dvd
      (hv.2.1.coprime_mul_right_right.of_dvd_right (Nat.div_dvd_of_dvd hd)) (square_div hs h2)
  dsimp only [splitDG, joinMSV]
  rw [Nat.mul_div_mul_right _ _ (Nat.pos_of_ne_zero hv.1), hg, Nat.div_mul_cancel hd,
    Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hs.ne_zero)]

lemma transform {a b X : ℕ} (ha : 1 ≤ a) (hb : b ≤ X) (G : ℝ)
    (B : Finset Pt) (N : ℕ) (w : Pt → ℝ) :
    (∑ d ∈ mods a b, ∑ g ∈ choices G d, signed B N w d g) =
      ∑ p ∈ pairs X, signed B N w p.1 p.2 *
        ∑ v ∈ spanV a b G p, hFun p.1 N v / v := by
  have he (p : Pair) : ∑ v ∈ spanV a b G p, hFun p.1 N v / v =
      ∑ v ∈ vals a b G p, hFun p.1 N v / v := by
    symm
    refine sum_filter_of_ne fun v _ h => ?_
    by_contra hn
    unfold Good at hn
    exact h (by rw [hFun, ite_eq_right hn, zero_div])
  have forward (i : Pair) (hi : i ∈ (mods a b).sigma (choices G)) :
      joinMSV (splitDG i) = i ∧ splitDG i ∈ (pairs X).sigma (vals a b G) := by
    rcases i with ⟨d,g⟩
    obtain ⟨hd,hg⟩ := mem_sigma.mp hi
    obtain ⟨hab,hc⟩ := mem_filter.mp hd
    obtain ⟨hdiv,hG⟩ := mem_filter.mp hg
    obtain ⟨hdiv,hf⟩ := mem_filter.mp hdiv
    have hd' := ha.trans (mem_Icc.mp hab).1
    obtain ⟨hj,hp,hv⟩ := split_spec hd' hc (Nat.mem_divisors.mp hdiv).1 hf
    refine ⟨hj,?_⟩
    generalize splitDG ⟨d,g⟩ = j at *
    rcases j with ⟨⟨m,s⟩,v⟩
    obtain ⟨⟨hm,hmd⟩,hc',hs,hf',h2⟩ := mem_pairs.mp hp
    have hdm : m*v = d := congrArg Sigma.fst hj
    have hgs : s*v = g := congrArg (fun z : Pair => z.2) hj
    exact mem_sigma.mpr ⟨mem_pairs.mpr ⟨⟨hm,hmd.trans ((mem_Icc.mp hab).2.trans hb)⟩,
      hc',hs,hf',h2⟩, (mem_vals hm (Nat.pos_of_ne_zero hf'.ne_zero)).mpr
      ⟨by rw [hdm]; exact mem_Icc.mp hab, by rw [hgs]; exact hG, hv⟩⟩
  simp_rw [he, mul_sum]
  rw [sum_sigma', sum_sigma']
  refine sum_nbij' splitDG joinMSV (fun i hi => (forward i hi).2) ?_
    (fun i hi => (forward i hi).1) ?_ ?_
  · rintro ⟨⟨m,s⟩,v⟩ hj
    obtain ⟨hp,hv⟩ := mem_sigma.mp hj
    obtain ⟨⟨hm,_⟩,hc,hs,hf,_⟩ := mem_pairs.mp hp
    obtain ⟨hab,hG,hv⟩ := (mem_vals hm (Nat.pos_of_ne_zero hf.ne_zero)).mp hv
    obtain ⟨hvm,hL⟩ := Nat.coprime_mul_iff_right.mp hv.2.1
    exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr hab, hc.mul_left hL⟩,
      mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨Nat.mul_dvd_mul hs dvd_rfl, mul_ne_zero (Nat.ne_of_gt hm) hv.1⟩,
        Nat.squarefree_mul_iff.mpr ⟨(hvm.of_dvd_right hs).symm,hf,hv.2.2⟩⟩,hG⟩⟩
  · rintro ⟨⟨m,s⟩,v⟩ hj
    obtain ⟨hp,hv⟩ := mem_sigma.mp hj
    exact join_spec hp (mem_filter.mp hv).2
  · intro i hi
    obtain ⟨hj,hp⟩ := forward i hi
    generalize splitDG i = j at *
    rcases j with ⟨⟨m,s⟩,v⟩
    obtain ⟨hp,hv⟩ := mem_sigma.mp hp
    obtain ⟨⟨hm,_⟩,_,hs,_,_⟩ := mem_pairs.mp hp
    rw [← hj]
    exact signed_mul B N w hm hs (mem_filter.mp hv).2

variable {P N X : ℕ} {B : Finset Pt} {u : Pt → ℕ} {w : Pt → ℝ}
  {S : Finset Pair} {T M : ℝ}

lemma coeff_le (m s : ℕ) : |(chi4Int m : ℝ) * ((μ s : ℤ) : ℝ)| ≤ 1 := by
  rw [abs_mul]
  have h : |((μ s : ℤ) : ℝ)| ≤ 1 := by
    rw [← Int.cast_abs]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_chi4Int_le_one _)).trans h

lemma abs_signed_le (hw : ∀ z, 0 ≤ w z) (m s : ℕ) :
    |signed B N w m s| ≤ act B N w m s + expct B N w m := by
  rw [signed, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (coeff_le _ _)).trans
    (abs_sub_small (act_nn hw _ _ _ _) (expct_nn hw _ _ _))

lemma abs_inner {a b : ℕ} (hb : b ≤ X) (G : ℝ) (p : Pair)
    (hf : ∀ q : ℕ, q.Prime → ¬ q^4 ∣ N) :
    |∑ v ∈ spanV a b G p, hFun p.1 N v / v| ≤ budget X 0 := by
  let V := vals a b G p
  have he : ∑ v ∈ V, hFun p.1 N v / v = ∑ v ∈ spanV a b G p, hFun p.1 N v / v := by
    refine sum_filter_of_ne fun v _ h => ?_
    by_contra hn
    unfold Good at hn
    exact h (by rw [hFun, ite_eq_right hn, zero_div])
  have hs : V ⊆ Icc 1 X := by
    intro v hv
    obtain ⟨h,hv⟩ := mem_filter.mp hv
    exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero hv.1,
      (mem_Icc.mp h).2.trans ((Nat.div_le_self _ _).trans hb)⟩
  have hc : ∀ v ∈ V, v.Coprime L :=
    fun v hv => (mem_filter.mp hv).2.2.1.coprime_mul_left_right
  rw [← he]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans (density_sum hf V hs hc 0))
  intro v hv
  have h : v ≠ 0 ∧ v.Coprime (p.1 * LConst) ∧ Squarefree v := (mem_filter.mp hv).2
  rw [hFun, ite_eq_left h, pow_zero, one_mul, abs_div, abs_mul, abs_of_nonneg
    (show 0 ≤ (rhoCount v N : ℝ) / v by positivity), abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) v)]
  change _ ≤ (rhoCount v N : ℝ) / (v : ℝ)^2
  rw [sq, ← div_div]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_left (by positivity) (coeff_le _ _)) (by positivity)

set_option maxHeartbeats 800000 in
lemma sum_expct_le (smp : Sample P N B u) (hw : ∀ z, 0 ≤ w z)
    (hm : ∀ z, w z ≤ M) (hs : S ⊆ pairs X) (ht : 0 ≤ T)
    (hc : ∀ p ∈ S, T^2 ≤ (p.2 : ℝ)) :
    T * ∑ p ∈ S, expct B N w p.1 ≤ M * (P : ℝ)^2 * budget X 1 := by
  let D := S.image Sigma.fst
  have hd (m : ℕ) (h : m ∈ D) :
      m ∈ Icc 1 X ∧ m.Coprime L ∧ ∃ k : ℕ, k^2 ∣ m ∧ T^2 ≤ k := by
    obtain ⟨⟨m,s⟩,hp,rfl⟩ := mem_image.mp h
    obtain ⟨h1,h2,_,_,h3⟩ := mem_pairs.mp (hs hp)
    exact ⟨mem_Icc.mpr h1,h2,s,h3,hc ⟨m,s⟩ hp⟩
  have he := density_saving smp.free D (X:=X) (fun m h => (hd m h).1)
    (fun m h => (hd m h).2.1) 1 T ht (fun m h => (hd m h).2.2)
  have hb : ∑ z ∈ B, w z ≤ M * (P : ℝ)^2 := by
    calc
      _ ≤ ∑ _z ∈ B, M := sum_le_sum fun z _ => hm z
      _ = M * B.card := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (inside_card smp.box)
        ((hw (0,0)).trans (hm (0,0)))
  have hsub : S ⊆ D.sigma Nat.divisors := by
    rintro ⟨m,s⟩ hp
    obtain ⟨⟨h,_⟩,_,hd',_,_⟩ := mem_pairs.mp (hs hp)
    exact mem_sigma.mpr ⟨mem_image_of_mem Sigma.fst hp, Nat.mem_divisors.mpr ⟨hd',Nat.ne_of_gt h⟩⟩
  calc
    _ ≤ T * ∑ p ∈ D.sigma Nat.divisors, expct B N w p.1 :=
      mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub
        (fun _ _ _ => expct_nn hw _ _ _)) ht
    _ = (∑ z ∈ B, w z) * (T * ∑ m ∈ D, tau m^1 * density N m) := by
      rw [sum_sigma, mul_left_comm (∑ z ∈ B, w z)]
      congr 1
      rw [mul_sum]
      refine sum_congr rfl fun m _ => ?_
      change (∑ _s ∈ m.divisors, expct B N w m) = _
      rw [sum_const, nsmul_eq_mul, pow_one]
      dsimp only [tau, expct]
      ring
    _ ≤ _ := mul_le_mul hb he
      (mul_nonneg ht (sum_nonneg fun m _ => mul_nonneg (pow_nonneg (tau_nonneg _) _)
        (by unfold density; positivity))) ((sum_nonneg fun z _ => hw z).trans hb)

lemma point_sum_le (smp : Sample P N B u) {z : Pt} (hz : z ∈ B)
    (hs : S ⊆ pairs X) {U : ℝ} (hu : 0 ≤ U)
    (hterm : ∀ r s : ℕ, 0 < r → s ∣ r → r ∣ u z → Squarefree s →
      s.Coprime L → (⟨r*s,s⟩ : Pair) ∈ S → T * term N z (r*s) s ≤ U) :
    T * ∑ p ∈ S, term N z p.1 p.2 ≤ tau (u z)^2 * U := by
  let R := S.filter (fun p => term N z p.1 p.2 ≠ 0)
  let f := fun p : Pair => (p.1 / p.2, p.2)
  have data (p : Pair) (hp : p ∈ R) :
      (f p).1 * p.2 = p.1 ∧ (f p).1 ∣ u z ∧ p.2 ∣ (f p).1 ∧
        T * term N z p.1 p.2 ≤ U := by
    rcases p with ⟨m,s⟩
    obtain ⟨h,hne⟩ := mem_filter.mp hp
    obtain ⟨⟨hpos,_⟩,hc,hd,hf,h2⟩ := mem_pairs.mp (hs h)
    have e := Nat.div_mul_cancel hd
    have hr := Nat.div_dvd_of_dvd hd
    have hpos' := Nat.pos_of_dvd_of_pos hr hpos
    have hu' := term_dvd smp hz hpos' (hc.of_dvd_left hr)
      (g:=s) (by rw [e]; exact hne)
    have hsr := square_div hf h2
    have ht := hterm _ s hpos' hsr hu' hf (hc.of_dvd_left hd) (by rw [e]; exact h)
    rw [e] at ht
    exact ⟨e,hu',hsr,ht⟩
  have hcard : R.card ≤ ((u z).divisors ×ˢ (u z).divisors).card := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro p hp
      obtain ⟨_,hr,hs',_⟩ := data p hp
      exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hr,(smp.pos z hz).ne'⟩,
        Nat.mem_divisors.mpr ⟨hs'.trans hr,(smp.pos z hz).ne'⟩⟩
    · intro p hp q hq he
      exact Sigma.ext (((data p hp).1.symm.trans
        (congrArg (fun t : Pt => t.1*t.2) he)).trans (data q hq).1)
        (heq_of_eq (congrArg Prod.snd he))
  rw [card_product, ← sq] at hcard
  have he : ∑ p ∈ R, term N z p.1 p.2 = ∑ p ∈ S, term N z p.1 p.2 :=
    sum_filter_of_ne fun _ _ hn => hn
  rw [← he, mul_sum]
  calc
    _ ≤ ∑ _p ∈ R, U := sum_le_sum fun p hp => (data p hp).2.2.2
    _ = (R.card : ℝ) * U := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold tau; exact_mod_cast hcard) hu

lemma act_sum_le (hw : ∀ z, 0 ≤ w z) (hm : ∀ z, w z ≤ M)
    {F : Pt → ℝ} {R : ℝ} (hn : ∀ z ∈ B, 0 ≤ F z)
    (hpoint : ∀ z ∈ B, T * ∑ p ∈ S, term N z p.1 p.2 ≤ F z)
    (havg : ∑ z ∈ B, F z ≤ (P:ℝ)^2 * R) :
    T * ∑ p ∈ S, act B N w p.1 p.2 ≤ M * (P : ℝ)^2 * R := by
  unfold act
  rw [sum_comm, mul_sum, mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left havg ((hw (0,0)).trans (hm (0,0))))
  rw [mul_sum]
  refine sum_le_sum fun z hz => ?_
  rw [← mul_sum, mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (hpoint z hz) (hw z)).trans
    (mul_le_mul_of_nonneg_right (hm z) (hn z hz))

lemma scaled_term {r s H : ℕ} (hr : 0 < r) (hf : Squarefree s) (hc : s.Coprime L)
    {z : Pt} (he : ht z = H) (hH : 0 < H) (ht' : 0 ≤ T) (hts : T^2 ≤ (s : ℝ)) :
    T * term N z (r*s) s ≤ tau s^2 * Real.sqrt H := by
  have hs : (0:ℝ) < s := by exact_mod_cast Nat.pos_of_ne_zero hf.ne_zero
  let g := s.gcd H
  have hgs : (g:ℝ) ≤ s := by exact_mod_cast Nat.gcd_le_left H (Nat.pos_of_ne_zero hf.ne_zero)
  have hgh : (g:ℝ) ≤ H := by
    exact_mod_cast Nat.gcd_le_right s hH
  have hmain : T * g ≤ Real.sqrt H * s := by
    refine le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity) ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    calc
      _ ≤ (s:ℝ) * ((H:ℝ) * s) := mul_le_mul hts
        (by rw [sq]; exact mul_le_mul hgh hgs (by positivity) (by positivity))
        (by positivity) hs.le
      _ = _ := by ring
  refine (mul_le_mul_of_nonneg_left (term_le hr hf hc) ht').trans ?_
  rw [wt, he, mass]
  calc
    _ = tau s^2 * (T * g / s) := by unfold g; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((div_le_iff₀ hs).mpr hmain) (sq_nonneg _)

def outerR (P : ℕ) := fullR P 2 + budget (4*P^2) 1
def tailR (P : ℕ) := fullR P 8 + logM P 0 + budget (4*P^2) 1

lemma weight_total (smp : Sample P N B u) (hw : ∀ z, 0 ≤ w z) (hm : ∀ z, w z ≤ M)
    (hs : S ⊆ pairs X) (ht : 0 ≤ T) (hc : ∀ p ∈ S, T^2 ≤ (p.2 : ℝ))
    {R : ℝ} (hA : T * ∑ p ∈ S, act B N w p.1 p.2 ≤ M * (P : ℝ)^2 * R) :
    T * ∑ p ∈ S, |signed B N w p.1 p.2| ≤ M * (P : ℝ)^2 * (R + budget X 1) := by
  refine (mul_le_mul_of_nonneg_left
    (sum_le_sum fun p _ => abs_signed_le (B:=B) (N:=N) hw p.1 p.2) ht).trans ?_
  rw [sum_add_distrib, mul_add, mul_add]
  exact add_le_add hA (sum_expct_le smp hw hm hs ht hc)

lemma small_weights (smp : Sample P N B u) (hw : ∀ z, 0 ≤ w z) (hm : ∀ z, w z ≤ M)
    (hs : S ⊆ pairs (4*P^2)) :
    ∑ p ∈ S, |signed B N w p.1 p.2| ≤ M * (P:ℝ)^2 * outerR P := by
  have hc : ∀ p ∈ S, (1:ℝ)^2 ≤ (p.2 : ℝ) := by
    rintro ⟨m,s⟩ hp
    obtain ⟨_,_,_,hf,_⟩ := mem_pairs.mp (hs hp)
    rw [one_pow]
    exact_mod_cast Nat.pos_of_ne_zero hf.ne_zero
  rw [← one_mul (∑ p ∈ S, |signed B N w p.1 p.2|)]
  refine weight_total smp hw hm hs zero_le_one hc ?_
  refine act_sum_le hw hm (F:=fun z => tau (u z)^2)
    (fun _ _ => sq_nonneg _) ?_ (full_m smp 2)
  intro z hz
  refine (point_sum_le smp hz hs zero_le_one ?_).trans (by rw [mul_one])
  intro r s hr _ _ hf _ _
  have hp := Nat.pos_of_ne_zero hf.ne_zero
  have h : ((fib (r*s) r N z).card : ℝ) ≤ (s:ℝ)^2 := by exact_mod_cast fib_bound hr z
  rw [one_mul, term, Nat.mul_div_cancel _ hp, one_div, inv_mul_le_iff₀ (by positivity), mul_one]
  exact h

lemma large_weights (smp : Sample P N B u) (hw : ∀ z, 0 ≤ w z) (hm : ∀ z, w z ≤ M)
    (hs : S ⊆ pairs (4*P^2)) (ht : 0 ≤ T) (hc : ∀ p ∈ S, T^2 ≤ (p.2 : ℝ)) :
    T * ∑ p ∈ S, |signed B N w p.1 p.2| ≤ M * (P:ℝ)^2 * tailR P := by
  refine weight_total smp hw hm hs ht hc ?_
  refine act_sum_le hw hm (F:=fun z => tau (u z)^8 + (SunD.ht z : ℝ))
    (fun _ _ => by positivity) ?_ ?_
  · intro z hz
    have hn := ht_pos smp.box hz
    refine le_trans (point_sum_le smp hz hs
      (U:=tau (u z)^2 * Real.sqrt (SunD.ht z)) (by positivity) ?_) ?_
    · intro r s hr hsr hu hf hL hmem
      refine (scaled_term hr hf hL rfl hn ht (hc ⟨r*s,s⟩ hmem)).trans ?_
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (tau_nonneg _)
        (tau_mono (smp.pos z hz).ne' (hsr.trans hu)) 2) (Real.sqrt_nonneg _)
    · have h := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) (SunD.ht z))
      nlinarith only [h, sq_nonneg (tau (u z)^4 - Real.sqrt (SunD.ht z)),
        sq_nonneg (tau (u z)^4), Nat.cast_nonneg (α:=ℝ) (SunD.ht z)]
  · rw [sum_add_distrib, mul_add]
    exact add_le_add (full_m smp 8) (avg_h smp.box)

open Filter

def loss (P : ℕ) := tailR P * budget (4*P^2) 0

lemma loss_bounds : Poly lg outerR ∧ Poly lg loss := by
  have h4 := poly_c lg_top (show (0:ℝ) ≤ 4 by norm_num)
  have hfull (j : ℕ) : Poly lg (fun P => fullR P j) :=
    (poly_c lg_top (by positivity : (0:ℝ) ≤ 2^(10*j))).mul
      (h4.mul (ns_id.budget nat_top (10*j)))
  have hX : NS (fun n : ℕ => (n:ℝ)) (fun n => 4*n^2) := by
    have h := ((ns_id.pow 2).two nat_top).two nat_top
    simpa only [← mul_assoc, show (2:ℕ)*2 = 4 from rfl] using h
  exact ⟨(hfull 2).add (hX.budget nat_top 1) lg_top,
    (((hfull 8).add (ns_id.logM nat_top 0) lg_top).add
      (hX.budget nat_top 1) lg_top).mul (hX.budget nat_top 0)⟩

def innerRange (P : ℕ) (B : ℝ) := Real.exp (B * (Real.log (lg P))^2)

lemma lower_endpoint {p : Pair} (hp : p ∈ pairs X) {Y V : ℝ}
    (hy : (p.2 : ℝ) ≤ Y) (hv : 0 ≤ V) (a : ℕ) :
    V ≤ (lo a (Y*V) p : ℝ) := by
  obtain ⟨m,s⟩ := p
  obtain ⟨_,_,_,hf,_⟩ := mem_pairs.mp hp
  have hs : (0:ℝ) < s := by exact_mod_cast Nat.pos_of_ne_zero hf.ne_zero
  calc
    _ ≤ Y*V / s := (le_div_iff₀ hs).mpr (by rw [mul_comm V]; exact mul_le_mul_of_nonneg_right hy hv)
    _ ≤ (⌈Y*V / (s:ℝ)⌉₊ : ℝ) := Nat.le_ceil _
    _ ≤ _ := Nat.cast_le.mpr (le_trans (le_max_right _ _) (le_max_right _ _))

lemma two_ranges {a b : ℕ} (ha : 1 ≤ a) (hb : b ≤ 4*P^2)
    (smp : Sample P N B u) (hw : ∀ z, 0 ≤ w z) (hm : ∀ z, w z ≤ M)
    {V Q : ℝ} (hv : 0 ≤ V) (hq : 0 ≤ Q) (ht : 1 ≤ T)
    (hin : ∀ m l r : ℕ, 1 ≤ m → m ≤ 4*P^2 → 1 ≤ l → r ≤ 4*P^2 → V ≤ l →
      |∑ v ∈ Icc l r, hFun m N v / v| ≤ Q) :
    |∑ d ∈ mods a b, ∑ g ∈ choices (T^4*V) d, signed B N w d g| ≤
      M * (P:ℝ)^2 * outerR P * Q + M * (P:ℝ)^2 * loss P / T := by
  let X := 4*P^2
  let G := T^4*V
  let pred := fun p : Pair => (p.2 : ℝ) ≤ T^4
  let I := (pairs X).filter pred
  let J := (pairs X).filter (fun p => ¬ pred p)
  let f := fun p : Pair => signed B N w p.1 p.2 *
    ∑ v ∈ spanV a b G p, hFun p.1 N v / v
  have hI : |∑ p ∈ I, f p| ≤ M * (P:ℝ)^2 * outerR P * Q := by
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
      (mul_le_mul_of_nonneg_right (small_weights smp hw hm (S:=I) (filter_subset _ _)) hq))
    rw [sum_mul]
    refine sum_le_sum ?_
    rintro ⟨m,s⟩ h
    obtain ⟨hp,hy⟩ := mem_filter.mp h
    obtain ⟨⟨h1,h2⟩,_,_,_,_⟩ := mem_pairs.mp hp
    dsimp only [f]
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (hin m (lo a G ⟨m,s⟩) (b/m) h1 h2 (le_max_left _ _) ((Nat.div_le_self _ _).trans hb)
        (lower_endpoint hp hy hv a)) (abs_nonneg _)
  have hT : 0 < T := zero_lt_one.trans_le ht
  have hc : ∀ p ∈ J, T^2 ≤ (p.2 : ℝ) := by
    intro p hp
    exact (pow_le_pow_right₀ ht (by decide : 2 ≤ 4)).trans (le_of_not_ge (mem_filter.mp hp).2)
  have hJ : |∑ p ∈ J, f p| ≤ M * (P:ℝ)^2 * loss P / T := by
    have he := large_weights smp hw hm (S:=J) (filter_subset _ _) hT.le hc
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ (∑ p ∈ J, |signed B N w p.1 p.2|) * budget X 0 := by
        rw [sum_mul]
        refine sum_le_sum fun p _ => ?_
        dsimp only [f]
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_inner hb G p smp.free) (abs_nonneg _)
      _ ≤ _ := by
        rw [le_div_iff₀ hT, mul_comm _ T, ← mul_assoc, loss, ← mul_assoc _ (tailR P)]
        exact mul_le_mul_of_nonneg_right he (budget_nn _ _)
  rw [transform ha hb]
  change |∑ p ∈ pairs X, f p| ≤ _
  rw [← sum_filter_add_sum_filter_not (pairs X) pred f]
  exact (abs_add_le _ _).trans (add_le_add hI hJ)

lemma finish_bound {x y Z A c b t : ℝ} {j k : ℕ} (hx : 1 ≤ x)
    (hy : 0 ≤ y) (hc : 0 < c)
    (hb : b ≤ x^j) (ht : t ≤ x^k) :
    y * Z^2 * b * (c / x^(A + (j:ℝ))) +
      y * Z^2 * t / x^(A + (k:ℝ) + 1) ≤ (y*c + y) * Z^2 / x^A := by
  have hx' := zero_lt_one.trans_le hx
  have hA := Real.rpow_pos_of_pos hx' A
  have hj := pow_pos hx' j
  have hk := pow_pos hx' k
  have h1 : t ≤ x^k * x := ht.trans (le_mul_of_one_le_right hk.le hx)
  calc
    _ ≤ y * Z^2 * x^j * (c / x^(A + (j:ℝ))) +
        y * Z^2 * (x^k * x) / x^(A + (k:ℝ) + 1) :=
      by
        exact add_le_add
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by positivity)) (by positivity))
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity))
    _ = _ := by
      rw [Real.rpow_add hx' A, Real.rpow_natCast, Real.rpow_add hx' _ 1,
        Real.rpow_one, Real.rpow_add hx' A, Real.rpow_natCast]
      field_simp

def rawSigned (B : Finset Pt) (N : ℕ) (w : Pt → ℝ) (d g : ℕ) : ℝ :=
  (chi4Int d : ℝ) * ((μ g : ℤ) : ℝ) *
    ((1 / (g:ℝ)^2) * (∑ z ∈ B, w z * (RliftNat d (d/g) N z : ℝ)) - expct B N w d)

lemma rawSigned_eq (B : Finset Pt) (N : ℕ) (w : Pt → ℝ) (d g : ℕ) :
    rawSigned B N w d g = signed B N w d g := by
  unfold rawSigned RliftNat signed
  rw [act_eq]

end SunLargeProj
