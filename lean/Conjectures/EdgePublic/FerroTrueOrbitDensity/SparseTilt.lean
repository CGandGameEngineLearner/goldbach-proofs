import Conjectures.EdgePublic.FerroTrueOrbitDensity.SparseGraph

noncomputable section
namespace FTOD
open Finset
open scoped Classical

variable {J : Type*}

def bern (S : Finset J) (p : ℝ) (A : Finset J) :=
  p^A.card * (1-p)^(S.card-A.card)

theorem bern_nn (S : Finset J) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (A : Finset J) :
    0 ≤ bern S p A :=
  mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp') _)

theorem bern_sum (S : Finset J) (p : ℝ) :
    ∑ A ∈ S.powerset, bern S p A = 1 := by
  have he := prod_add (fun _ : J => p) (fun _ => 1-p) S
  simp only [add_sub_cancel,prod_const,one_pow] at he
  refine Eq.trans ?_ he.symm
  exact sum_congr rfl fun A hA => by rw [bern,card_sdiff_of_subset (mem_powerset.mp hA)]

theorem bern_odds (S : Finset J) {p : ℝ} (hp : p < 1) (A : Finset J) (hs : A ⊆ S) :
    bern S p A = (1-p)^S.card * (p/(1-p))^A.card := by
  have hh := sub_pos.mpr hp
  rw [bern,div_pow,← mul_div_assoc,eq_div_iff (by positivity : (1-p)^A.card ≠ 0),mul_assoc,
    ← pow_add,Nat.sub_add_cancel (card_le_card hs),mul_comm]

namespace Conflicts
variable (G : Conflicts J)

def activation (S : Finset J) (p : ℝ) (f : Finset J → ℝ) : ℝ :=
  ∑ A ∈ S.powerset, bern S p A * f (G.isolated A)

theorem activation_const (S : Finset J) (p c : ℝ) :
    G.activation S p (fun _ => c) = c := by
  rw [activation,← sum_mul,bern_sum,one_mul]

theorem activation_mono {S : Finset J} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {f g : Finset J → ℝ} (hf : ∀ A ⊆ S, G.Independent A → f A ≤ g A) :
    G.activation S p f ≤ G.activation S p g := by
  refine sum_le_sum fun A hA => mul_le_mul_of_nonneg_left
    (hf _ ((G.isolated_sub _).trans (mem_powerset.mp hA)) (G.isolated_independent _))
    (bern_nn _ hp hp' _)

theorem activation_odds (S : Finset J) {p : ℝ} (hp : p < 1) (f : Finset J → ℝ) :
    G.activation S p f =
    (1-p)^S.card * ∑ A ∈ S.powerset, (p/(1-p))^A.card * f (G.isolated A) := by
  rw [activation,mul_sum]
  exact sum_congr rfl fun A hA => by rw [bern_odds _ hp _ (mem_powerset.mp hA),mul_assoc]

theorem clusters_exp (S : Finset J) {d : ℕ} (hd : G.Degree d)
    {t : ℝ} (ht : 0 ≤ t) (ht' : 2 * (d:ℝ) * t ≤ 1) :
    G.clusters S t ≤ Real.exp (S.card * (d:ℝ) * 3 * t^2) := by
  have hp : (1+t)^(2*d) ≤ (3:ℝ) := by
    calc
      _ ≤ (Real.exp t)^(2*d) :=
        pow_le_pow_left₀ (by positivity) (by rw [add_comm]; exact Real.add_one_le_exp _) _
      _ = Real.exp (2 * (d:ℝ) * t) := by rw [← Real.exp_nat_mul]; push_cast; rfl
      _ ≤ Real.exp 1 := Real.exp_le_exp.mpr ht'
      _ ≤ _ := by linarith [Real.exp_one_lt_d9]
  refine (G.clusters_le hd ht S).trans ?_
  have hu : 1+(d:ℝ)*t^2*(1+t)^(2*d) ≤ Real.exp (d*t^2*3) := by
    rw [add_comm]
    exact (add_le_add_left (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (d:ℝ)*t^2)) _).trans
      (Real.add_one_le_exp _)
  refine (pow_le_pow_left₀ (by positivity) hu S.card).trans_eq ?_
  rw [← Real.exp_nat_mul]
  congr 1
  ring

private theorem charge (S : Finset J) {t : ℝ} (ht : 0 ≤ t)
    (f g : Finset J → ℝ) (hg : ∀ A, 0 ≤ g A)
    (hle : ∀ A, f A ≤ g (G.isolated A) * t^(G.remainder A).card) :
    (∑ A ∈ S.powerset, f A) ≤ (∑ A ∈ S.powerset, g A) * G.clusters S t := by
  rw [clusters,sum_mul_sum,sum_sigma']
  refine sum_cover (fun p => p.2 ∪ p.1) (fun p _ => mul_nonneg (hg _) (pow_nonneg ht _)) ?_
  intro A hA
  have hs := mem_powerset.mp hA
  exact ⟨⟨G.isolated A,G.remainder A⟩,mem_sigma.mpr
    ⟨mem_powerset.mpr ((G.isolated_sub _).trans hs),mem_filter.mpr
      ⟨mem_powerset.mpr ((G.rem_sub _).trans hs),G.rem_dense A⟩⟩,G.rem_union _,hle A⟩

theorem deletion (S : Finset J) {z b : ℝ} (hz : 0 ≤ z) (hb : 1 ≤ b)
    (w : J → ℝ) (hw : ∀ x, 0 ≤ w x) (hw' : ∀ x, w x ≤ b) :
    let Z := ∑ A ∈ S.powerset, z^A.card * ∏ x ∈ G.isolated A, w x
    let P := ∏ x ∈ S, (1 + z*w x)
    Z ≤ P * G.clusters S (z*b) ∧ P ≤ Z * G.clusters S (z*b) := by
  have hb0 : 0 ≤ b := zero_le_one.trans hb
  have he : (∏ x ∈ S, (1 + z*w x)) = ∑ A ∈ S.powerset, z^A.card * ∏ x ∈ A, w x := by
    rw [prod_one_add]
    simp only [prod_mul_distrib,prod_const]
  dsimp only
  rw [he]
  constructor
  · refine G.charge S (by positivity) _ _ (fun A => mul_nonneg (pow_nonneg hz _)
      (prod_nonneg fun x _ => hw x)) ?_
    intro A
    have hu := pow_le_pow_left₀ (by positivity : 0 ≤ z)
      (le_mul_of_one_le_right hz hb) (G.remainder A).card
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hu
      (mul_nonneg (pow_nonneg hz _) (prod_nonneg fun x _ => hw x)))
    rw [mul_right_comm,← pow_add,add_comm (G.isolated A).card,G.rem_card]
  · refine G.charge S (by positivity) _ _ (fun A => mul_nonneg (pow_nonneg hz _)
      (prod_nonneg fun x _ => hw x)) ?_
    intro A
    have hu : (∏ x ∈ G.remainder A, w x) ≤ b^(G.remainder A).card := by
      rw [← prod_const]
      exact prod_le_prod₀ (fun x _ => hw x) (fun x _ => hw' x)
    rw [← prod_sdiff (f := w) (G.isolated_sub A)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu
      (prod_nonneg fun x _ => hw x)) (pow_nonneg hz _)).trans_eq ?_
    rw [mul_pow]
    have hp := congrArg (fun n : ℕ => z^n) (G.rem_card A)
    rw [pow_add] at hp
    rw [← hp,show G.isolated (G.isolated A) = G.isolated A from G.isolated_independent _]
    ring

def penalty (m d : ℕ) (p : ℝ) := (m:ℝ) * d * 108 * p^2

theorem bern_compare (S : Finset J) {d : ℕ} (hd : G.Degree d)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/2) (hpd : 12 * (d:ℝ) * p ≤ 1)
    (w : J → ℝ) (hw : ∀ x, 0 ≤ w x) (hw' : ∀ x, w x ≤ 3) :
    let Z := G.activation S p (fun A => ∏ x ∈ A, w x)
    let P := ∏ x ∈ S, (1-p+p*w x)
    Z ≤ P * Real.exp (penalty S.card d p) ∧ P ≤ Z * Real.exp (penalty S.card d p) := by
  have hp1 : p < 1 := by linarith
  have hn := sub_pos.mpr hp1
  let z := p / (1-p)
  have hz : 0 ≤ z := div_nonneg hp hn.le
  have hzp : z*3 ≤ 6*p := by
    have : z ≤ 2*p := (div_le_iff₀ hn).mpr (by nlinarith)
    linarith
  have he : (∏ x ∈ S, (1-p+p*w x)) = (1-p)^S.card * ∏ x ∈ S, (1+z*w x) := by
    rw [← prod_const,← prod_mul_distrib]
    refine prod_congr rfl fun x _ => ?_
    dsimp [z]
    field_simp
  have hdeg : 2*(d:ℝ)*(z*3) ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_left hzp (Nat.cast_nonneg (α:=ℝ) d)]
  have hc := G.clusters_exp S hd (show 0 ≤ z*3 by positivity) hdeg
  have hc' : G.clusters S (z*3) ≤ Real.exp (penalty S.card d p) := by
    refine hc.trans (Real.exp_le_exp.mpr ?_)
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hzp 2)
      (by positivity : 0 ≤ (S.card:ℝ)*d*3)).trans_eq ?_
    unfold penalty
    ring
  obtain ⟨ha,hb⟩ := G.deletion S hz (by norm_num : (1:ℝ) ≤ 3) w hw hw'
  dsimp only
  rw [he,G.activation_odds _ hp1, mul_assoc,mul_assoc]
  constructor
  · refine mul_le_mul_of_nonneg_left (ha.trans (mul_le_mul_of_nonneg_left hc' ?_))
      (pow_nonneg hn.le _)
    exact prod_nonneg fun x _ => add_nonneg zero_le_one (mul_nonneg hz (hw x))
  · refine mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left hc' ?_))
      (pow_nonneg hn.le _)
    exact sum_nonneg fun A _ => mul_nonneg (pow_nonneg hz _) (prod_nonneg fun x _ => hw x)

end Conflicts
end FTOD

end

noncomputable section
namespace FTOD.Conflicts
open Finset
open scoped Classical

variable {J : Type*} (G : Conflicts J)

theorem scalar_exp {p x : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hx : |x| ≤ 1) :
    Real.exp (p*x) ≤ 1-p+p*Real.exp x ∧ 1-p+p*Real.exp x ≤ Real.exp (p*x+p*x^2) := by
  constructor
  · have he := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ x)
      (sub_nonneg.mpr hp') hp (sub_add_cancel 1 p)
    simpa only [smul_eq_mul,mul_zero,zero_add,Real.exp_zero,mul_one] using he
  · refine le_trans ?_ (Real.add_one_le_exp _)
    linarith only [mul_le_mul_of_nonneg_left
      (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hx)).2 hp]

def err (m d : ℕ) (p a b : ℝ) : ℝ :=
  (m:ℝ) * (p*a + p*(a+b)^2 + 108*d*p^2)

theorem tilt (S : Finset J) {d : ℕ} (hd : G.Degree d)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/2) (hpd : 12 * (d:ℝ) * p ≤ 1)
    {a b : ℝ} (_ha : 0 ≤ a) (_hb : 0 ≤ b) (hab : a+b ≤ 1)
    (v : J → ℝ) (hv : ∀ x, |v x| ≤ b) {c : ℝ} (hc : |c| ≤ a) :
    let Z := G.activation S p (fun A => Real.exp (∑ x ∈ A, (v x + c)))
    let P := Real.exp (p * ∑ x ∈ S, v x)
    Real.exp (-err S.card d p a b) * P ≤ Z ∧ Z ≤ Real.exp (err S.card d p a b) * P := by
  have hx (x : J) : |v x+c| ≤ a+b :=
    (abs_add_le _ _).trans ((add_le_add (hv x) hc).trans_eq (add_comm b a))
  have hc' (x : J) : Real.exp (v x+c) ≤ 3 :=
    (Real.exp_le_exp.mpr (le_of_abs_le ((hx x).trans hab))).trans (by linarith [Real.exp_one_lt_d9])
  obtain ⟨h1,h2⟩ := G.bern_compare S hd hp hp' hpd (fun x => Real.exp (v x+c))
    (fun x => (Real.exp_pos _).le) hc'
  have hu (x : J) := scalar_exp hp (by linarith) ((hx x).trans hab)
  have hl : Real.exp (p * ∑ x ∈ S, (v x+c)) ≤
      ∏ x ∈ S, (1-p+p*Real.exp (v x+c)) := by
    rw [mul_sum,Real.exp_sum]
    exact prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) (fun x _ => (hu x).1)
  have hh : (∏ x ∈ S, (1-p+p*Real.exp (v x+c))) ≤
      Real.exp (∑ x ∈ S, (p*(v x+c)+p*(a+b)^2)) := by
    rw [Real.exp_sum]
    refine prod_le_prod₀ (fun x _ => (Real.exp_pos _).le.trans (hu x).1) fun x _ => ?_
    refine (hu x).2.trans (Real.exp_le_exp.mpr (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hp)))
    exact sq_le_sq.mpr ((hx x).trans (le_abs_self _))
  dsimp only
  simp_rw [Real.exp_sum _ (fun x => v x+c)]
  constructor
  · apply le_of_mul_le_mul_right _ (Real.exp_pos (penalty S.card d p))
    refine le_trans ?_ (hl.trans h2)
    rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp,sum_add_distrib,sum_const,nsmul_eq_mul]
    unfold err penalty
    have ht := mul_nonneg hp (sq_nonneg (a+b))
    have hc0 := mul_le_mul_of_nonneg_left (abs_le.mp hc).1 hp
    linarith only [mul_le_mul_of_nonneg_left (hc0.trans' (sub_le_self _ ht))
      (Nat.cast_nonneg (α:=ℝ) S.card)]
  · refine h1.trans ((mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).trans ?_)
    rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    simp only [sum_add_distrib,mul_add,← mul_sum,sum_const,nsmul_eq_mul]
    unfold err penalty
    linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (abs_le.mp hc).2 hp)
      (Nat.cast_nonneg (α:=ℝ) S.card)]

variable {L : Type*} [Fintype L]

def spectrum (S : Finset J) (w : L → ℝ) (v : L → J → ℝ) (p : ℝ) :=
  ∑ i, w i * Real.exp (p * ∑ x ∈ S, v i x)

def shifted (w : L → ℝ) (v : L → J → ℝ) (c : ℝ) (A : Finset J) :=
  ∑ i, w i * Real.exp (∑ x ∈ A, (v i x + c))

theorem shifted_tilt (S : Finset J) {d : ℕ} (hd : G.Degree d)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/2) (hpd : 12 * (d:ℝ) * p ≤ 1)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b ≤ 1)
    (v : L → J → ℝ) (hv : ∀ i x, |v i x| ≤ b) (w : L → ℝ) (hw : ∀ i, 0 ≤ w i)
    {c : ℝ} (hc : |c| ≤ a) :
    Real.exp (-err S.card d p a b) * spectrum S w v p ≤ G.activation S p (shifted w v c) ∧
    G.activation S p (shifted w v c) ≤ Real.exp (err S.card d p a b) * spectrum S w v p := by
  have ht (i : L) := G.tilt S hd hp hp' hpd ha hb hab (v i) (hv i) hc
  simp only [activation,shifted,spectrum,mul_sum]
  rw [sum_comm (s := S.powerset)]
  constructor
  · refine sum_le_sum fun i _ => ?_
    rw [mul_left_comm]
    have hi := mul_le_mul_of_nonneg_left (ht i).1 (hw i)
    unfold activation at hi
    simpa only [mul_sum,mul_left_comm (w i) (bern _ _ _)] using hi
  · refine sum_le_sum fun i _ => ?_
    rw [mul_left_comm (Real.exp _) (w i)]
    have hi := mul_le_mul_of_nonneg_left (ht i).2 (hw i)
    unfold activation at hi
    simpa only [mul_sum,mul_left_comm (w i) (bern _ _ _)] using hi

theorem transfer {S : Finset J} {d : ℕ} (hd : G.Degree d)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/2) (hpd : 12 * (d:ℝ) * p ≤ 1)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b ≤ 1)
    (v : L → J → ℝ) (hv : ∀ i x, |v i x| ≤ b) (w : L → ℝ) (hw : ∀ i, 0 ≤ w i)
    (f : Finset J → ℝ)
    (hf : ∀ A ⊆ S, G.Independent A →
      shifted w v (-a) A ≤ f A ∧ f A ≤ shifted w v a A) :
    Real.exp (-err S.card d p a b) * spectrum S w v p ≤ G.activation S p f ∧
    G.activation S p f ≤ Real.exp (err S.card d p a b) * spectrum S w v p := by
  have ht (c : ℝ) (hc : |c| ≤ a) := G.shifted_tilt S hd hp hp' hpd ha hb hab v hv w hw hc
  have hp1 : p ≤ 1 := by linarith
  exact ⟨(ht (-a) (by rw [abs_neg,abs_of_nonneg ha])).1.trans
    (G.activation_mono hp hp1 (fun A hA hi => (hf A hA hi).1)),
    (G.activation_mono hp hp1 (fun A hA hi => (hf A hA hi).2)).trans
      (ht a (abs_of_nonneg ha).le).2⟩

theorem log_transfer {S : Finset J} {d : ℕ} (hd : G.Degree d)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/2) (hpd : 12 * (d:ℝ) * p ≤ 1)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b ≤ 1)
    (v : L → J → ℝ) (hv : ∀ i x, |v i x| ≤ b) (w : L → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : 0 < spectrum S w v p) (f : Finset J → ℝ)
    (hf : ∀ A ⊆ S, G.Independent A →
      shifted w v (-a) A ≤ f A ∧ f A ≤ shifted w v a A) :
    |Real.log (G.activation S p f) - Real.log (spectrum S w v p)| ≤ err S.card d p a b := by
  obtain ⟨hl,hu⟩ := G.transfer hd hp hp' hpd ha hb hab v hv w hw f hf
  have hn := mul_pos (Real.exp_pos (-err S.card d p a b)) hs
  have h1 := Real.log_le_log hn hl
  have h2 := Real.log_le_log (hn.trans_le hl) hu
  rw [Real.log_mul (Real.exp_pos _).ne' hs.ne',Real.log_exp] at h1 h2
  exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩

end FTOD.Conflicts

end
