import Conjectures.Goldbach.DswBreachCut.HighMoment

/- ResidueSlope -/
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

def nz (F : Type) [Field F] [Fintype F] (m : ℕ) :=
  (univ : Finset (V F m)).filter fun x => x.val ≠ 0

structure Slope (D S : F[X]) (f : F[X] → F[X] → F[X]) : Prop where
  first : ∀ a μ C, C ∣ S → C ∣ f a μ → C ∣ a
  second : ∀ a μ ν P, P ∣ S*D → P ∣ f a μ-f a ν → P ∣ S*(μ-ν)

variable {f₀ : F[X] → F[X] → F[X]}

lemma nz_card (hc : C.Monic) (m : ℕ) :
    ((nz F m).filter fun x => C ∣ x.val).card * Fintype.card F^C.natDegree ≤
      Fintype.card F^m := by
  by_cases hm : C.natDegree ≤ m
  · apply le_trans (Nat.mul_le_mul_right _ (multiple_count hc hm (nz F m)))
    rw [← pow_add,Nat.sub_add_cancel hm]
  have h : (nz F m).filter (fun x => C ∣ x.val) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨hz,hx⟩ := mem_filter.mp hx
    have hx' := (mem_filter.mp hz).2
    exact hm ((natDegree_le_of_dvd hx hx').trans ((mem_lt_iff hx').mp x.property).le)
  simp [h]

lemma residue_card (hp : P.Monic) (hd : D.Monic) (h : P ∣ S*D) (hf : Slope D S f₀)
    (x : F[X]) :
    ((univ : Finset (V F D.natDegree)).filter fun μ => P ∣ f₀ x μ.val).card *
      Fintype.card F^(P/common P S 0).natDegree ≤ Fintype.card F^D.natDegree := by
  have hdv := common_class hp h (B := (0:F[X])) (by simp)
  have hm := (div_monic_of_mem_monicDivisors hp (mem_filter.mp (common_mem hp S 0)).1).1
  have hh := natDegree_le_of_dvd hdv hd.ne_zero
  apply le_trans (Nat.mul_le_mul_right _
    (show ((univ : Finset (V F D.natDegree)).filter fun μ => P ∣ f₀ x μ.val).card ≤
        Fintype.card F^(D.natDegree-(P/common P S 0).natDegree) from ?_))
  · rw [← pow_add,Nat.sub_add_cancel hh]
  refine same_res_card hm hh id Function.injective_id.injOn ?_
  intro μ hμ ν hν
  exact common_class hp (hf.second x μ.val ν.val P h (dvd_sub (mem_filter.mp hμ).2
    (mem_filter.mp hν).2)) (by simp)

lemma slope_count (hp : P.Monic) (hd : D.Monic) (h : P ∣ S*D) (hf : Slope D S f₀)
    (m : ℕ) :
    (∑ x ∈ nz F m, ∑ μ : V F D.natDegree,
      if P ∣ f₀ x.val μ.val then Fintype.card F^P.natDegree else 0) ≤
      Fintype.card F^(m+D.natDegree) := by
  let C := common P S 0
  have hc := common_monic hp S 0
  obtain ⟨hn,he,_⟩ := div_monic_of_mem_monicDivisors hp (mem_filter.mp (common_mem hp S 0)).1
  have h1 : P.natDegree = C.natDegree+(P/C).natDegree := by
    rw [← hc.natDegree_mul hn,he]
  let g (x : V F m) := ∑ μ : V F D.natDegree,
    if P ∣ f₀ x.val μ.val then Fintype.card F^P.natDegree else 0
  have hv (x : V F m) : g x ≤ if C ∣ x.val then
      Fintype.card F^C.natDegree * Fintype.card F^D.natDegree else 0 := by
    by_cases hx : C ∣ x.val
    · rw [ite_eq_left hx]
      unfold g
      rw [← sum_filter,sum_const,smul_eq_mul,h1,pow_add,mul_left_comm]
      exact Nat.mul_le_mul_left _ (residue_card hp hd h hf x.val)
    rw [ite_eq_right hx]
    unfold g
    apply le_of_eq
    apply sum_eq_zero
    intro μ _
    obtain ⟨hP,hS,_⟩ := dvd_common.mp (dvd_refl C)
    exact ite_eq_right fun hv => hx (hf.first x.val μ.val C hS (hP.trans hv))
  apply le_trans (sum_le_sum fun x _ => hv x)
  rw [← sum_filter,sum_const,smul_eq_mul,← mul_assoc,pow_add]
  exact Nat.mul_le_mul_right _ (nz_card hc m)


def fee (D S x : F[X]) := scale (normalize (S*D)) x 0

lemma fee_pos (D S x : F[X]) : 0 < fee D S x := scale_pos ..

lemma fee_sum (hk : lossAt F N K) (hd : D.Monic) (hs : S ≠ 0)
    (hn : (S*D).natDegree ≤ N) (hf : Slope D S f₀) (m : ℕ) :
    (∑ x ∈ nz F m, ∑ μ : V F D.natDegree, fee D S (f₀ x.val μ.val)) ≤
      (K:ℝ)*(Fintype.card F:ℝ)^(m+D.natDegree) := by
  have hm := monic_normalize (mul_ne_zero hs hd.ne_zero)
  apply le_trans (sum_le_sum fun x _ => sum_le_sum fun μ _ =>
    scale_one hm (f₀ x.val μ.val) 0)
  simp_rw [sum_comm (t := monicDivisors (normalize (S*D)))]
  have hh : ((monicDivisors (normalize (S*D))).card : ℝ) ≤ K := by
    exact_mod_cast hk _ hm.ne_zero (by rwa [natDegree_normalize])
  apply le_trans _ (mul_le_mul_of_nonneg_right hh (by positivity))
  rw [← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun P hp => ?_
  obtain ⟨hp,hv⟩ := (mem_monicDivisors_iff hm.ne_zero).mp hp
  have h := (normalize_associated _).dvd_iff_dvd_right.mp hv
  have ht := Nat.cast_le (α := ℝ) |>.mpr (slope_count hp hd h hf m)
  push_cast at ht
  exact ht

omit [Fintype F] in
lemma residue (D a μ : F[X]) (s : Fin k → F) (d : ℕ) : D ∣ center D a μ s d - μ := by
  apply (mul_dvd_mul_iff_right (monic_X_pow k).ne_zero).mp
  have h := dvd_modByMonic_sub (cutLeft a μ s d) (D*X^k)
  convert h using 1
  have hh := center_mod D d a μ s
  unfold cutLeft at hh ⊢
  linear_combination hh

omit [Fintype F] in
lemma primitive (L : Form F[X]) : IsCoprime L.S L.u :=
  ⟨-L.t,L.v,by linear_combination L.det⟩

omit [Fintype F] in
lemma slope_of_class {A : F[X]} {e : F[X] → F[X] → F[X]}
    (hc : IsCoprime S U)
    (he : ∀ u μ ν, D ∣ A*(e u μ-e u ν) - (μ-ν)) :
    Slope D S (fun u μ => U*u+S*e u μ) := by
  constructor
  · intro u μ C h1 h2
    exact (hc.of_isCoprime_of_dvd_left h1).dvd_of_dvd_mul_left
      ((dvd_add_left (dvd_mul_of_dvd_left h1 _)).mp h2)
  intro u μ ν P hp h
  rw [add_sub_add_left_eq_sub,← mul_sub] at h
  have hh := hp.trans (mul_dvd_mul_left S (he u μ ν))
  convert dvd_sub (dvd_mul_of_dvd_right h A) hh using 1
  ring

end Central
end DswBreach.Switch
end
end

/- Atlas -/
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

variable {t : Fin k → F}

structure Atlas (h : Split L a b w) (D : F[X]) (s t : Fin k → F) (d : ℕ) where
  e : F[X] → F[X] → F[X]
  y : F[X] → F[X] → F[X]
  xform : ∀ u μ, Affine h.left D (center D (horizontal h*u) μ s d) (w.2.1*(h.adj.α*u)) (e u μ)
  yform : ∀ v ν, Affine h.right (-D) (-(center D (vertical h*v) ν t d)) (w.2.1*(h.adj.β*v)) (y v ν)
  cp : IsCoprime (factor w) D

lemma atlas_exists (h : Split L a b w) (hc : IsCoprime (factor w) D)
    (s t : Fin k → F) (d : ℕ) : Nonempty (Atlas h D s t d) := by
  have hx (u μ : F[X]) := parameter h.left_monic (hc.symm.of_isCoprime_of_dvd_right h.left_dvd)
    (center D (horizontal h*u) μ s d) (w.2.1*(h.adj.α*u))
  have hy (v ν : F[X]) := parameter h.right_monic
    (hc.symm.of_isCoprime_of_dvd_right h.right_dvd).neg_left
    (-(center D (vertical h*v) ν t d)) (w.2.1*(h.adj.β*v))
  choose e he using hx
  choose y hv using hy
  exact ⟨⟨e,y,he,hv,hc⟩⟩

lemma affine_mod (he : Affine P D (center D a μ s d) p E) :
    D ∣ p+P*E-μ := by
  obtain ⟨x,hx⟩ := origin he
  rw [hx,add_sub_right_comm]
  exact dvd_add (residue ..) (dvd_mul_right _ _)

lemma affine_mod' (he : Affine P (-D) (-(center D a μ s d)) p E) :
    D ∣ p+P*E+μ := by
  obtain ⟨x,hx⟩ := origin he
  rw [hx,neg_mul,← neg_add,neg_add_eq_sub,dvd_sub_comm,add_sub_right_comm]
  exact dvd_add (residue ..) (dvd_mul_right _ _)

namespace Atlas
variable (p : Atlas h D s t d)

def block (μ ν : F[X]) : Block h D μ ν s t d where
  e u := p.e u μ
  y₀ v := p.y v ν
  he u := p.xform u μ
  hy v := p.yform v ν
  cp := p.cp

def dx (u μ : F[X]) := h.adj.N.u*u+h.adj.N.S*p.e u μ
def dy (v ν : F[X]) := h.adj.N.v*v+h.adj.N.S*p.y v ν

lemma dx_slope : Slope D h.adj.N.S p.dx := by
  apply slope_of_class (A := h.left) (primitive h.adj.N)
  intro u μ ν
  have h1 := affine_mod (p.xform u μ)
  have h2 := affine_mod (p.xform u ν)
  convert dvd_sub h1 h2 using 1
  ring

lemma dy_slope : Slope D h.adj.N.S p.dy := by
  have hp : IsCoprime h.adj.N.S h.adj.N.v := primitive h.adj.N.flip
  apply slope_of_class (A := -h.right) hp
  intro v μ ν
  have h1 := affine_mod' (p.yform v μ)
  have h2 := affine_mod' (p.yform v ν)
  convert dvd_sub h2 h1 using 1
  ring

def form (u v μ ν : F[X]) := ((p.block μ ν).params u v).quad

lemma det (u v μ ν : F[X]) : (p.form u v μ ν).det = -D^2*u*v :=
  ((p.block μ ν).params u v).determinant

lemma form_U (u v μ ν : F[X]) : (p.form u v μ ν).U = -D * p.dx u μ := rfl
lemma form_V (u v μ ν : F[X]) : (p.form u v μ ν).V' = D * p.dy v ν := rfl
lemma form_S (u v μ ν : F[X]) : (p.form u v μ ν).S = -D^2 * h.adj.N.S := rfl

end Atlas
end Central
end DswBreach.Switch
end
end

/- TwoBias -/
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

variable {Q : Quad F} {η : ℕ}

def turn (Q : Quad F) : Quad F := ⟨Q.S,Q.V',Q.U,Q.T⟩

omit [Fintype F] in
lemma turn_eval (Q : Quad F) (x y : F[X]) : (turn Q).eval x y = Q.eval y x := by
  simp only [turn,Quad.eval]
  ring

omit [Fintype F] in
lemma turn_det (Q : Quad F) : (turn Q).det = Q.det := by
  simp only [turn,Quad.det]
  rw [mul_comm Q.V']

lemma turn_bias (Q : Quad F) (hg : G.Monic) (n : ℕ) :
    (turn Q).bias G n = Q.bias G n := by
  have h := Nat.le_refl (G.natDegree+n)
  rw [← (turn Q).box_mean hg h h,← Q.box_mean hg h h]
  simp only [Quad.boxSum,Quad.raw,turn_eval]
  rw [sum_comm]

structure Major (Q : Quad F) (G : F[X]) (l n : ℕ) (A : ℝ) : Prop where
  low : |Q.bias G l| ≤ A
  top : ∀ t ≤ n, |Q.bias G t-Q.bias G l| ≤ A / (Fintype.card F:ℝ)^(min t l)

lemma Major.mono {A B : ℝ} (h : Major Q G l n A) (he : A ≤ B) :
    Major Q G l n B :=
  ⟨h.low.trans he,fun t ht => (h.top t ht).trans (div_le_div_of_nonneg_right he (by positivity))⟩

lemma Major.symm {A : ℝ} (hg : G.Monic) (h : Major (turn Q) G l n A) :
    Major Q G l n A := by
  constructor
  · rw [← turn_bias Q hg]
    exact h.low
  intro t ht
  rw [← turn_bias Q hg,← turn_bias Q hg l]
  exact h.top t ht

lemma major_of (hg : G.Monic) (hd : Q.det ≠ 0) (hr : R ≠ 0)
    (hc : ∀ A, A ∣ Q.S → A ∣ Q.U → A ∣ R) (l n : ℕ) :
    Major Q G l n (Q.allowance G R (max n l)) :=
  ⟨Q.bias_bound hg hd hr hc (le_max_right ..),
    fun _ ht => Q.bias_regular hg hd hr hc (ht.trans (le_max_left ..)) (le_max_right ..)⟩

def room (Q : Quad F) (i j z l η : ℕ) :=
  η = 0 ∨ (η ≤ i ∧ η ≤ j ∧ η ≤ l ∧ z+2+η ≤ Q.S.natDegree+i+j)

lemma board_cap (F : Type) [Field F] [Fintype F] (H : Finset (Quad.Point F i j)) (e : ℕ)
    (h : i+j ≤ e) : (H.card:ℝ) ≤ ((i:ℝ)+1)*(Fintype.card F:ℝ)^e := by
  have h1 : H.card ≤ Fintype.card F^(i+j) := by
    simpa [Quad.Point,card_V,pow_add] using card_le_univ H
  have hh : (H.card:ℝ) ≤ (Fintype.card F:ℝ)^e := by
    exact_mod_cast h1.trans (Nat.pow_le_pow_right Fintype.card_pos h)
  exact hh.trans (le_mul_of_one_le_left (by positivity) (by simp))

lemma room.low (h : room Q i j z l η) (hs : Q.S ≠ 0) :
    ((Q.lows i j z).card:ℝ) ≤ ((i:ℝ)+1)*(Fintype.card F:ℝ)^(i+j-η) := by
  rcases h with rfl|⟨hi,hj,_,hh⟩
  · exact board_cap F _ _ (by omega)
  exact Q.low_cap hs hi hj (by omega)

lemma room.top (h : room Q i j z l η) (hs : Q.S ≠ 0) (t : ℕ) :
    ((Q.band i j (z+t)).card:ℝ) ≤ ((i:ℝ)+1)*(Fintype.card F:ℝ)^(i+j-η+min t l) := by
  rcases h with rfl|⟨hi,hj,hl,hh⟩
  · exact board_cap F _ _ (by omega)
  exact Q.band_cap hs hi hj hl hh t

lemma center_le (hs : Q.S ≠ 0) (h : room Q i j z l η) {A : ℝ} (hb : Major Q G l n A) :
    |Q.central G i j z l n| ≤
      ((n:ℝ)+2)*(((i:ℝ)+1)*(Fintype.card F:ℝ)^(i+j-η)*A) := by
  let c := ((i:ℝ)+1)*(Fintype.card F:ℝ)^(i+j-η)*A
  rw [Quad.central]
  apply le_trans (b := c+((n:ℝ)+1)*c) _ (le_of_eq (by unfold c;ring))
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · rw [abs_mul,Nat.abs_cast,abs_neg]
    exact mul_le_mul (h.low hs) hb.low (abs_nonneg _) (by positivity)
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply le_trans (sum_le_card_nsmul _ _ c ?_) (by simp)
  intro t ht
  rw [abs_mul,Nat.abs_cast]
  apply le_trans (mul_le_mul (h.top hs t) (hb.top t (Nat.le_of_lt_succ (mem_range.mp ht)))
    (abs_nonneg _) (by positivity))
  rw [pow_add _ (i+j-η)]
  unfold c
  exact le_of_eq (by field_simp)

end Central
end DswBreach.Switch
end
end

/- BiasCharge -/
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

def divisor (D S X₀ : F[X]) := D * EuclideanDomain.gcd (S*D) X₀

omit [Fintype F] in
lemma divisor_ne (hd : D.Monic) (hs : S ≠ 0) (x : F[X]) : divisor D S x ≠ 0 := by
  apply mul_ne_zero hd.ne_zero
  intro he
  have hh := EuclideanDomain.gcd_dvd_left (S*D) x
  rw [he,zero_dvd_iff] at hh
  exact mul_ne_zero hs hd.ne_zero hh

omit [Fintype F] in
lemma divisor_dvd (h1 : C ∣ -D^2*S) (h2 : C ∣ D*x) : C ∣ divisor D S x := by
  rw [show -D^2*S = -(D*(S*D)) by ring,dvd_neg] at h1
  rw [divisor,EuclideanDomain.gcd_eq_gcd_ab,mul_add,← mul_assoc D (S*D),← mul_assoc D x]
  exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _)

lemma divisor_price (hd : D.Monic) (hs : S ≠ 0) (x : F[X]) :
    (Fintype.card F:ℝ)^(divisor D S x).natDegree ≤
      (Fintype.card F:ℝ)^D.natDegree * fee D S x := by
  let Z := normalize (S*D)
  have hm := monic_normalize (mul_ne_zero hs hd.ne_zero)
  have hh : EuclideanDomain.gcd (S*D) x ∣ common Z x 0 :=
    dvd_common.mpr ⟨(normalize_associated _).dvd_iff_dvd_right.mpr (EuclideanDomain.gcd_dvd_left _ _),
      EuclideanDomain.gcd_dvd_right _ _,dvd_zero _⟩
  have h := natDegree_le_of_dvd hh (common_monic hm x 0).ne_zero
  rw [fee,scale,← pow_add]
  exact pow_le_pow_right₀ (Nat.one_le_cast.mpr Fintype.card_pos)
    (natDegree_mul_le.trans (Nat.add_le_add_left h _))

def price₀ (K q : ℝ) (r g n : ℕ) :=
  K*q^r*(((g+n:ℕ):ℝ)+1)+1

lemma price₀_nonneg (K r g n : ℕ) :
    0 ≤ price₀ K (Fintype.card F) r g n := by
  unfold price₀
  positivity

lemma allowance_fee (hd : D.Monic) (hs : S ≠ 0) {Q : Quad F}
    (hk : (monicDivisors Q.det).card ≤ K) (G x : F[X]) (n : ℕ) :
    Q.allowance G (divisor D S x) n ≤
      price₀ K (Fintype.card F) D.natDegree G.natDegree n * fee D S x := by
  have hh : (1:ℝ) ≤ fee D S x := one_le_pow₀ (Nat.one_le_cast.mpr Fintype.card_pos)
  have ht : ((monicDivisors Q.det).card:ℝ) ≤ K := by exact_mod_cast hk
  unfold Quad.allowance price₀
  rw [add_mul,one_mul]
  refine add_le_add ?_ hh
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul ht (divisor_price hd hs x) (by positivity) (by positivity)) (by positivity))
  exact le_of_eq (by ring)

namespace Atlas

variable {t : Fin k → F} (p : Atlas h D s t d) {u v : F[X]}

lemma first_bound (hd : D.Monic) (hs : L.S ≠ 0) (hg : G.Monic)
    (hv : (p.form u v μ ν).det ≠ 0) (hk : (monicDivisors (p.form u v μ ν).det).card ≤ K)
    (l n : ℕ) :
    Major (p.form u v μ ν) G l n
      (price₀ K (Fintype.card F) D.natDegree G.natDegree (max n l) * fee D h.adj.N.S (p.dx u μ)) := by
  have hn := Parameters.nonzero_s h hs
  apply Major.mono _ (allowance_fee hd hn hk _ _ _)
  apply major_of hg hv (divisor_ne hd hn _)
  intro P h1 h2
  rw [p.form_U,neg_mul,dvd_neg] at h2
  exact divisor_dvd h1 h2

lemma second_bound (hd : D.Monic) (hs : L.S ≠ 0) (hg : G.Monic)
    (hv : (p.form u v μ ν).det ≠ 0) (hk : (monicDivisors (p.form u v μ ν).det).card ≤ K)
    (l n : ℕ) :
    Major (p.form u v μ ν) G l n
      (price₀ K (Fintype.card F) D.natDegree G.natDegree (max n l) * fee D h.adj.N.S (p.dy v ν)) := by
  have hn := Parameters.nonzero_s h hs
  have h1 : (monicDivisors (turn (p.form u v μ ν)).det).card ≤ K := by rw [turn_det];exact hk
  apply Major.symm hg
  apply Major.mono _ (allowance_fee hd hn h1 _ _ _)
  apply major_of hg (by rw [turn_det];exact hv) (divisor_ne hd hn _)
  exact fun _ hx hy => divisor_dvd hx hy

end Atlas
end Central
end DswBreach.Switch
end
end

/- CenterEnergy -/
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

def bill (q K : ℝ) (i j n l η r g : ℕ) :=
  (n+2:ℝ)*((i+1:ℝ)*q^(i+j-η)*price₀ K q r g (max n l))

lemma mixed {X A B : ℝ} (hx : |X| ≤ A) (hy : |X| ≤ B) :
    X^2 ≤ A*B := by
  rw [← sq_abs X,sq]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

namespace Atlas
variable {t : Fin k → F} (p : Atlas h D s t d) {u v : F[X]} {η : ℕ}

lemma nz_det (hd : D.Monic) (hu : u ≠ 0) (hv : v ≠ 0) :
    (p.form u v μ ν).det ≠ 0 := by
  rw [p.det]
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hd.ne_zero)) hu) hv

lemma cap_aux {k i j η n z s c : ℕ} (hh : k+(c+i+j)=s+(z+n)) (he : η ≠ 0)
    (hn : η ≤ n-(k-s)-2) : z+2+η ≤ c+i+j := by omega

lemma cap (hs : L.S ≠ 0) (hd : D.Monic)
    (ha : (p.block μ ν).Layout i j z n) (hi : η ≤ i) (hj : η ≤ j)
    (hl : η ≤ l) (hn : η ≤ n-(k-L.S.natDegree)-2) :
    room (p.form u v μ ν) i j z l η := by
  by_cases he : η = 0
  · exact Or.inl he
  refine Or.inr ⟨hi,hj,hl,?_⟩
  have hh := ha.cross hd hs u v
  exact cap_aux hh he hn

theorem central_square (μ ν : F[X]) (hd : D.Monic) (hs : L.S ≠ 0) (hg : G.Monic)
    (ha : (p.block μ ν).Layout i j z n) (hi : η ≤ i) (hj : η ≤ j)
    (hl : η ≤ l) (hn : η ≤ n-(k-L.S.natDegree)-2)
    (hu : u ≠ 0) (hv : v ≠ 0)
    (hk : (monicDivisors (-D^2*u*v)).card ≤ K) :
    ((p.form u v μ ν).central G i j z l n)^2 ≤
      bill (Fintype.card F) K i j n l η D.natDegree G.natDegree ^2 *
        fee D h.adj.N.S (p.dx u μ) * fee D h.adj.N.S (p.dy v ν) := by
  have he := p.nz_det (μ := μ) (ν := ν) hd hu hv
  have hc := p.cap (u := u) (v := v) (μ := μ) (ν := ν) hs hd ha hi hj hl hn
  have h1 : (monicDivisors (p.form u v μ ν).det).card ≤ K := by rw [p.det];exact hk
  have h2 : (p.form u v μ ν).S ≠ 0 := ((p.block μ ν).params u v).s_ne hd hs
  apply le_trans (mixed (center_le h2 hc (p.first_bound hd hs hg he h1 l n))
    (center_le h2 hc (p.second_bound hd hs hg he h1 l n)))
  unfold bill
  exact le_of_eq (by ring)

end Atlas

lemma mass_product {A B U V : Type} (a : Finset A) (b : Finset B) (c : Finset U) (d : Finset V)
    (f : U → A → ℝ) (g : V → B → ℝ) (k : ℝ) :
    (∑ μ ∈ a, ∑ ν ∈ b, ∑ u ∈ c, ∑ v ∈ d, k*f u μ*g v ν) =
      k*(∑ u ∈ c, ∑ μ ∈ a, f u μ)*(∑ v ∈ d, ∑ ν ∈ b, g v ν) := by
  simp only [← mul_sum,← sum_mul]
  rw [sum_comm (s := a) (t := c),sum_comm (s := b) (t := d)]

end Central
end DswBreach.Switch
end
end

/- CenterSum -/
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

def centerTax (q K : ℝ) (i j n l η r g m₁ m₂ : ℕ) :=
  bill q K i j n l η r g ^2 * (K*q^(m₁+r)) * (K*q^(m₂+r))

theorem sum_central (hd : D.Monic) (hs : L.S ≠ 0) (hg : G.Monic)
    (ha : ∀ μ ν, (p.block μ ν).Layout i j z n) (hi : η ≤ i) (hj : η ≤ j)
    (hl : η ≤ l) (hn : η ≤ n-(k-L.S.natDegree)-2)
    (hk : lossAt F N K) (hN : (h.adj.N.S*D).natDegree ≤ N)
    (hk' : ∀ u ∈ nz F m, ∀ v ∈ nz F r, (monicDivisors (-D^2*u.val*v.val)).card ≤ K) :
    (∑ μ : V F D.natDegree, ∑ ν : V F D.natDegree, ∑ u ∈ nz F m, ∑ v ∈ nz F r,
      ((p.form u.val v.val μ.val ν.val).central G i j z l n)^2) ≤
      centerTax (Fintype.card F) K i j n l η D.natDegree G.natDegree m r := by
  apply le_trans (sum_le_sum fun μ _ => sum_le_sum fun ν _ =>
    sum_le_sum fun u hu => sum_le_sum fun v hv =>
      p.central_square μ.val ν.val hd hs hg (ha _ _) hi hj hl hn (mem_filter.mp hu).2 (mem_filter.mp hv).2
        (hk' u hu v hv))
  erw [mass_product (univ : Finset (V F D.natDegree)) (univ : Finset (V F D.natDegree)) (nz F m) (nz F r)
    (fun u μ => fee D h.adj.N.S (p.dx u.val μ.val))
    (fun v ν => fee D h.adj.N.S (p.dy v.val ν.val)),centerTax]
  have h₀ := Parameters.nonzero_s h hs
  exact mul_le_mul (mul_le_mul_of_nonneg_left (fee_sum hk hd h₀ hN p.dx_slope m)
    (sq_nonneg _)) (fee_sum hk hd h₀ hN p.dy_slope r)
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => (fee_pos ..).le) (by positivity)

end Atlas
end Central
end DswBreach.Switch
end
end

/- AtlasMoment -/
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

open Block
variable {ζ δ c : ℕ} {ψ : AddChar F ℂ}

structure Size (G : F[X]) (z δ H ζ l i j m r n : ℕ) : Prop where
  block_eq : ∀ μ ν, (p.block μ ν).Layout i j ζ n
  origin : z = (G*factor w).natDegree+l
  norm : z = (factor w).natDegree+ζ
  level : δ+H = z
  left : δ = i+h.left.natDegree
  right : δ = j+h.right.natDegree
  um : m+(horizontal h).natDegree = d+1
  vm : r+(vertical h).natDegree = d+1
  ample : min i j ≤ min m r

structure Range (_ : Atlas h D s t d) (G : F[X]) (N K m r n : ℕ) : Prop where
  loss : lossAt F N K
  coeff : L.S.natDegree ≤ N
  cap : G.natDegree+n ≤ N
  source : (h.adj.N.S*D).natDegree ≤ N
  det : ∀ u ∈ nz F m, ∀ v ∈ nz F r, (monicDivisors (-D^2*u.val*v.val)).card ≤ K

def gap (_ : Atlas h D s t d) (G : F[X]) (z δ H : ℕ) (u v μ ν : F[X]) :=
  difference D z δ H L (horizontal h*u) (vertical h*v)
    (center D (horizontal h*u) μ s d) (center D (vertical h*v) ν t d) w G

variable {p}

lemma exact_gap (o : p.Size G z δ H ζ l i j m r n)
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
  have he := (p.block μ ν).height hd hs hA.li.le hA.lj.le hu hv hA.ceiling.le
  exact ((p.block μ ν).params u.val v.val).decompose hs.1 hg o.origin o.level o.left o.right
    o.norm he

lemma high_energy (o : p.Size G z δ H ζ l i j m r n)
    (hd : D.Monic) (hs : shapeAt L s t) (hg : G.Monic)
    (hψ : ψ ≠ 1) (hk : lossAt F N K) (ht : L.S.natDegree ≤ N) (hn : G.natDegree+n ≤ N)
    (hb : enough i j k L.S.natDegree n m r G.natDegree D.natDegree c) :
    (∑ μ : V F D.natDegree, ∑ ν : V F D.natDegree, ∑ u ∈ nz F m, ∑ v ∈ nz F r,
      ((p.form u.val v.val μ.val ν.val).high G i j ζ n)^2) ≤
      (Fintype.card F:ℝ)^(D.natDegree+D.natDegree) * highCost (Fintype.card F) K i n c := by
  have h0 (μ ν : F[X]) :
      (∑ u ∈ nz F m, ∑ v ∈ nz F r, ((p.form u.val v.val μ ν).high G i j ζ n)^2) ≤
        highCost (Fintype.card F) K i n c := by
    apply le_trans _ ((o.block_eq μ ν).high_bound hd hs hg hψ hk ht hn o.um o.vm o.ample hb)
    apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ (nz F m))
      (f := fun u => ∑ v ∈ nz F r, ((p.form u.val v.val μ ν).high G i j ζ n)^2)
      (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _))
    exact sum_le_sum fun u _ => sum_le_sum_of_subset_of_nonneg (subset_univ (nz F r))
      (fun _ _ _ => sq_nonneg _)
  apply le_trans (sum_le_sum fun μ _ => sum_le_sum fun ν _ => h0 μ.val ν.val)
  rw [sum_const,sum_const,card_univ,card_V,nsmul_eq_mul,nsmul_eq_mul,Nat.cast_pow,pow_add,mul_assoc]


def totalCost (q K : ℝ) (i j n l η c rd g m r H : ℕ) :=
  2*(q^(H+H))^2 * (q^(rd+rd) * highCost q K i n c + centerTax q K i j n l η rd g m r)

lemma mix_square (a b q : ℝ) : ((a+b)*q)^2 ≤ 2*q^2*(a^2+b^2) := by
  nlinarith only [sq_nonneg ((a-b)*q)]

theorem moment (o : p.Size G z δ H ζ l i j m r n)
    (hd : D.Monic) (hs : shapeAt L s t) (hg : G.Monic)
    (hψ : ψ ≠ 1) (hk : p.Range G N K m r n)
    (hi : η ≤ i) (hj : η ≤ j) (hl : η ≤ l) (hn : η ≤ n-(k-L.S.natDegree)-2)
    (hb : enough i j k L.S.natDegree n m r G.natDegree D.natDegree c) :
    (∑ μ : V F D.natDegree, ∑ ν : V F D.natDegree, ∑ u ∈ nz F m, ∑ v ∈ nz F r,
      (p.gap G z δ H u.val v.val μ.val ν.val)^2) ≤
      totalCost (Fintype.card F) K i j n l η c D.natDegree G.natDegree m r H := by
  simp_rw [exact_gap o hd hs hg]
  apply le_trans (sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
    sum_le_sum fun _ _ => mix_square ..)
  simp only [← mul_sum,sum_add_distrib,totalCost]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add (high_energy o hd hs hg hψ hk.loss hk.coeff hk.cap hb)
    (p.sum_central hd hs.1 hg o.block_eq hi hj hl hn hk.loss hk.source hk.det)

end Atlas
end Central
end DswBreach.Switch
end
end
