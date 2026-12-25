import Conjectures.Goldbach.DswBreachCut.WeilBand

/- Reciprocal -/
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


namespace Reciprocal
variable (L : Form F[X]) {ψ : AddChar F ℂ} {α β : F[X]}

def integral (ψ : AddChar F ℂ) (P a b : F[X]) (c : F[X] → F[X] → ℂ) :=
  ∑ x : V F P.natDegree, ∑ y : V F P.natDegree, c x.val y.val *
    (residueChar F ψ P (a*x.val)*residueChar F ψ P (b*y.val))

lemma integral_sum {ι : Type} (ψ : AddChar F ℂ) (P a b : F[X]) (s : Finset ι)
    (c : ι → F[X] → F[X] → ℂ) :
    integral ψ P a b (fun x y => ∑ i ∈ s, c i x y) =
      ∑ i ∈ s, integral ψ P a b (c i) := by
  simp only [integral,sum_mul]
  rw [sum_comm (s := s)]
  exact sum_congr rfl fun _ _ => sum_comm

lemma integral_mul (ψ : AddChar F ℂ) (P a b : F[X]) (z : ℂ) (c : F[X] → F[X] → ℂ) :
    integral ψ P a b (fun x y => z * c x y) = z * integral ψ P a b c := by
  simp only [integral,mul_sum,mul_assoc]

omit [Fintype F] in
lemma quotient (hd : D.Monic) (x : F[X]) : D*x/D = x :=
  mul_left_cancel₀ hd.ne_zero (EuclideanDomain.mul_div_cancel' hd.ne_zero (dvd_mul_right _ _))

lemma both_multiples (hd : D.Monic) (hp : P.Monic) (c : F[X] → F[X] → ℂ) :
    (∑ x : V F (D*P).natDegree, ∑ y : V F (D*P).natDegree,
      if D ∣ x.val ∧ D ∣ y.val then c x.val y.val else 0) =
     ∑ x : V F P.natDegree, ∑ y : V F P.natDegree, c (D*x.val) (D*y.val) := by
  have he (x : F[X]) : (∑ y : V F (D*P).natDegree,
      if D ∣ x ∧ D ∣ y.val then c x y.val else 0) =
     if D ∣ x then ∑ y : V F P.natDegree, c x (D*y.val) else 0 := by
    by_cases hx : D ∣ x
    · simp only [hx,true_and,↓reduceIte]
      rw [← sum_filter,sum_multiples_box hd hp (c x)]
    · simp [hx]
  simp_rw [he]
  rw [← sum_filter,sum_multiples_box hd hp (fun x => ∑ y : V F P.natDegree, c x (D*y.val))]

def dilate (D : F[X]) (c : F[X] → F[X] → ℂ) (x y : F[X]) :=
  if D ∣ x ∧ D ∣ y then c (x/D) (y/D) else 0

lemma integral_dilate (hd : D.Monic) (hp : P.Monic) (ψ : AddChar F ℂ) (a b : F[X])
    (c : F[X] → F[X] → ℂ) :
    integral ψ (D*P) a b (dilate D c) = integral ψ P a b c := by
  unfold integral dilate
  simp only [ite_mul,zero_mul]
  rw [both_multiples hd hp (fun x y => c (x/D) (y/D) *
    (residueChar F ψ (D*P) (a*x)*residueChar F ψ (D*P) (b*y)))]
  simp_rw [quotient hd,mul_left_comm a D,mul_left_comm b D,char_scale ψ hd hp]

def piece (P α β C x y : F[X]) :=
  ((moebius F C : ℂ)/(Fintype.card F:ℂ)^C.natDegree) * L.hit (P/C) α β x y

lemma piece_eval (hp : P.Monic) (hc : C ∈ monicDivisors P) (hψ : ψ ≠ 1) (a b α β : F[X]) :
    integral ψ P a b (piece L P α β C) =
    if C ∣ a ∧ C ∣ b then (moebius F C:ℂ) * (Fintype.card F:ℂ)^C.natDegree *
      L.deltaSum ψ (P/C) α β (a/C) (b/C) else 0 := by
  have hm := ((mem_monicDivisors_iff hp.ne_zero).mp hc).1
  obtain ⟨hn,he,_⟩ := div_monic_of_mem_monicDivisors hp hc
  unfold piece
  rw [integral_mul]
  generalize P/C = J at hn he ⊢
  subst P
  change _ * L.liftedSum ψ J C C α β a b = _
  rw [L.lifted_sum hm hm hn hψ]
  split
  · have hq : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    rw [pow_add]
    field_simp
  · rw [mul_zero]


def part (P α β x y : F[X]) := ∑ C ∈ monicDivisors P, piece L P α β C x y

lemma part_eval (hp : P.Monic) (hψ : ψ ≠ 1) (a b α β : F[X]) :
    integral ψ P a b (part L P α β) = L.deltaMu ψ P α β a b := by
  unfold part
  rw [integral_sum ψ P a b _ (piece L P α β),Form.deltaMu,divisors3,sum_filter]
  exact sum_congr rfl fun _ h => piece_eval L hp h hψ a b α β

def layer (P α β D x y : F[X]) :=
  (Fintype.card F:ℂ)^D.natDegree * dilate D (part L (P/D) (α/D) (β/D)) x y

lemma layer_eval (hp : P.Monic) (hd : D ∈ divisors3 P α β) (hψ : ψ ≠ 1) (a b : F[X]) :
    integral ψ P a b (layer L P α β D) = (Fintype.card F:ℂ)^D.natDegree *
      L.deltaMu ψ (P/D) (α/D) (β/D) a b := by
  have hm := ((mem_divisors3 hp.ne_zero).mp hd).1
  obtain ⟨hn,he,_⟩ := div_monic_of_mem_monicDivisors hp (mem_filter.mp hd).1
  unfold layer
  rw [integral_mul,← part_eval L hn hψ]
  generalize P/D = J at hn he ⊢
  subst P
  rw [integral_dilate hm hn]

def coefficient (P α β x y : F[X]) :=
  ∑ D ∈ divisors3 P α β, layer L P α β D x y

theorem fourier (hp : P.Monic) (hψ : ψ ≠ 1) (a b α β : F[X]) :
    L.deltaSum ψ P a b α β = integral ψ P a b (coefficient L P α β) := by
  unfold coefficient
  rw [integral_sum ψ P a b _ (layer L P α β),L.delta_reciprocal ψ hp hψ]
  exact sum_congr rfl fun _ h => (layer_eval L hp h hψ a b).symm

end Reciprocal
end DswBreach.Switch
end
end

/- FibreMass -/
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


namespace Reciprocal
variable (L : Form F[X]) {ψ : AddChar F ℂ} {α β : F[X]}

open FruitG1.Collapse
variable {N : ℕ}
lemma tau_pair (ht : lossAt F N K) (hp : P.Monic) (hn : P.natDegree ≤ N)
    {p : ℝ} (h0 : 0 ≤ p) (f : F[X] → F[X] → ℝ)
    (he : ∀ D ∈ monicDivisors P, ∀ C ∈ monicDivisors (P/D), f D C ≤ p) :
    (∑ D ∈ monicDivisors P, ∑ C ∈ monicDivisors (P/D), f D C) ≤ (K:ℝ)^2 * p := by
  have h1 : ((monicDivisors P).card:ℝ) ≤ K := by exact_mod_cast ht P hp.ne_zero hn
  apply le_trans (b := ∑ _ ∈ monicDivisors P, (K:ℝ)*p)
  · refine sum_le_sum fun D hd => ?_
    obtain ⟨hm,hh,_⟩ := div_monic_of_mem_monicDivisors hp hd
    have h2 : ((monicDivisors (P/D)).card:ℝ) ≤ K := by
      have hv : P/D ∣ P := ⟨D,by rw [mul_comm];exact hh.symm⟩
      exact_mod_cast ht (P/D) hm.ne_zero ((natDegree_le_of_dvd hv hp.ne_zero).trans hn)
    apply le_trans (sum_le_card_nsmul _ _ _ (he D hd))
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right h2 h0
  rw [sum_const,nsmul_eq_mul,sq,mul_assoc]
  exact mul_le_mul_of_nonneg_right h1 (by positivity)

lemma row_cap (hp : P.Monic) (hd : D.Monic) (hc : C.Monic) (h : D*C ∣ P)
    (S U B R : F[X]) :
    coeffRow D C S U B R ≤ (Fintype.card F:ℝ)^(common P S 0).natDegree := by
  have hq : (0:ℝ) < Fintype.card F := by positivity
  have h1 : (1:ℝ) ≤ Fintype.card F := Nat.one_le_cast.mpr Fintype.card_pos
  have h2 := testBound (hd.mul hc) D S U B R
  obtain ⟨ha,hb,_⟩ := dvd_common.mp (dvd_refl (common (D*C) S U))
  have hm := ((mem_divisors3 hp.ne_zero).mp (common_mem hp S 0)).1
  have hv : common (D*C) S U ∣ common P S 0 :=
    dvd_common.mpr ⟨ha.trans h,hb,dvd_zero _⟩
  apply le_trans (le_abs_self _)
  rw [coeffRow,abs_mul,abs_mul,abs_of_nonneg (pow_nonneg hq.le _)]
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_right (mu_bound C) (by positivity)) h2
    (abs_nonneg _) (by positivity))
  rw [one_mul,hd.natDegree_mul hc,pow_add,← mul_div_assoc,mul_div_mul_left _ _ (by positivity)]
  exact (div_le_self (by positivity) (one_le_pow₀ h1)).trans
    (pow_le_pow_right₀ h1 (natDegree_le_of_dvd hv hm.ne_zero))

lemma mass_cap (ht : lossAt F N K) (hp : P.Monic) (hn : P.natDegree ≤ N) (Q : Quad F) :
    (∑ x : V F P.natDegree, ∑ y : V F P.natDegree, Q.hit P x.val y.val) ≤
      (K:ℝ)^2 * (Fintype.card F:ℝ)^(common P Q.S 0).natDegree *
        (Fintype.card F:ℝ)^P.natDegree := by
  have h : Q.mass P ≤ (K:ℝ)^2 * (Fintype.card F:ℝ)^(common P Q.S 0).natDegree := by
    rw [Quad.mass,density_formula hp]
    refine tau_pair ht hp hn (by positivity) _ fun D hd C hc => ?_
    have hD := ((mem_monicDivisors_iff hp.ne_zero).mp hd).1
    obtain ⟨hm,he,_⟩ := div_monic_of_mem_monicDivisors hp hd
    obtain ⟨hC,hv⟩ := (mem_monicDivisors_iff hm.ne_zero).mp hc
    exact row_cap hp hD hC ((mul_dvd_mul_left D hv).trans (dvd_of_eq he)) _ _ _ _
  simp only [Q.line_eq]
  exact (div_le_iff₀ (by positivity : (0:ℝ) < (Fintype.card F:ℝ)^P.natDegree)).mp h


omit [Fintype F] in
lemma common_monic (hp : P.Monic) (a b : F[X]) : (common P a b).Monic :=
  ((mem_divisors3 hp.ne_zero).mp (common_mem hp a b)).1

omit [Fintype F] in
lemma common_mul (P A B : F[X]) :
    common P (A*B) 0 ∣ common P A 0 * common P B 0 := by
  obtain ⟨h1,h2,_⟩ := dvd_common.mp (dvd_refl (common P (A*B) 0))
  obtain ⟨a,b,ha,hb,he⟩ := exists_dvd_and_dvd_of_dvd_mul h2
  rw [he] at h1 ⊢
  exact mul_dvd_mul (dvd_common.mpr ⟨(dvd_mul_right a b).trans h1,ha,dvd_zero _⟩)
    (dvd_common.mpr ⟨(dvd_mul_left b a).trans h1,hb,dvd_zero _⟩)

omit [Fintype F] in
lemma common_cost (hp : P.Monic) (hc : C.Monic) (A B : F[X]) :
    (common P (C*(A*B)) 0).natDegree ≤ C.natDegree +
      ((common P A 0).natDegree + (common P B 0).natDegree) := by
  have hd := (common_mul P C (A*B)).trans (mul_dvd_mul
    (dvd_common.mp (dvd_refl (common P C 0))).2.1 (common_mul P A B))
  have ha := common_monic hp A 0
  have hb := common_monic hp B 0
  have h := natDegree_le_of_dvd hd (hc.mul (ha.mul hb)).ne_zero
  rwa [hc.natDegree_mul (ha.mul hb),ha.natDegree_mul hb] at h

def pull (A C α β x y t : F[X]) : Quad F :=
  ⟨C*(A*L.S),C*(L.S*x+L.u*α),C*(L.S*y+L.v*β),t⟩

omit [Fintype F] in
lemma expand (A C α β x y u v : F[X]) :
    C * L.value α β (x+A*u) (y+A*v) =
      C * L.value α β x y + A * (pull L A C α β x y 0).eval u v := by
  simp only [Form.value,pull,Quad.eval]
  ring

omit [Fintype F] in
lemma exists_hit (ha : A.Monic) (P C α β x y : F[X]) :
    ∃ t, ∀ u v, A*P ∣ C * L.value α β (x+A*u) (y+A*v) →
      P ∣ (pull L A C α β x y t).eval u v := by
  by_cases h : A ∣ C * L.value α β x y
  · obtain ⟨t,ht⟩ := h
    refine ⟨t, fun u v h => (mul_dvd_mul_iff_left ha.ne_zero).mp ?_⟩
    rw [expand,ht,← mul_add] at h
    simpa only [pull,Quad.eval,zero_add,add_assoc] using h
  · refine ⟨0, fun u v hv => False.elim (h ?_)⟩
    rw [expand] at hv
    exact (dvd_add_left (dvd_mul_right A _)).mp ((dvd_mul_right A P).trans hv)

def soft (P C α β x y : F[X]) : ℝ :=
  (if P ∣ C * L.value α β x y then 1 else 0) / (Fintype.card F:ℝ)^C.natDegree

lemma soft_nonneg (P C α β x y : F[X]) : 0 ≤ soft L P C α β x y := by
  unfold soft
  split <;> positivity

lemma soft_le (P C α β x y : F[X]) : soft L P C α β x y ≤ 1 := by
  have hq : (1:ℝ) ≤ Fintype.card F := Nat.one_le_cast.mpr Fintype.card_pos
  rw [soft,div_le_iff₀ (by positivity),one_mul]
  apply le_trans _ (one_le_pow₀ hq)
  split <;> norm_num

lemma soft_fibre (ht : lossAt F N K) (hp : P.Monic) (hn : P.natDegree ≤ N) (ha : A.Monic)
    (hc : C.Monic) (α β x y : F[X]) :
    (∑ u : V F P.natDegree, ∑ v : V F P.natDegree, soft L (A*P) C α β (x+A*u.val) (y+A*v.val)) ≤
      (K:ℝ)^2 * (Fintype.card F:ℝ)^((common P A 0).natDegree + (common P L.S 0).natDegree) *
        (Fintype.card F:ℝ)^P.natDegree := by
  obtain ⟨t,he⟩ := exists_hit L ha P C α β x y
  let Q := pull L A C α β x y t
  simp only [soft,← sum_div]
  rw [div_le_iff₀ (by positivity)]
  apply le_trans _ ((mass_cap ht hp hn Q).trans _)
  · refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
    rw [Quad.hit]
    split_ifs with h k k
    · exact le_rfl
    · exact False.elim (k (he _ _ h))
    · norm_num
    · norm_num
  have hq : (1:ℝ) ≤ Fintype.card F := Nat.one_le_cast.mpr Fintype.card_pos
  have hh := pow_le_pow_right₀ hq (common_cost hp hc A L.S)
  rw [pow_add] at hh
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh
    (by positivity : (0:ℝ) ≤ (K:ℝ)^2)) (by positivity))
  exact le_of_eq (by ring)

end Reciprocal
end DswBreach.Switch
end
end

/- Coefficient -/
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


namespace Reciprocal
variable (L : Form F[X]) {ψ : AddChar F ℂ} {α β : F[X]}

open FruitG1.Collapse OddTwin.Char3Prop26Final
variable {N : ℕ}

def scale (P α β : F[X]) : ℝ := (Fintype.card F:ℝ)^(common P α β).natDegree

lemma scale_pos (P α β : F[X]) : 0 < scale P α β := by
  unfold scale
  positivity

omit [Fintype F] in
lemma coarse (hp : P.Monic) (hd : D ∈ divisors3 P α β) (hc : C ∈ monicDivisors (P/D))
    (hx : D ∣ x) (hy : D ∣ y) (hv : P/D/C ∣ L.value (α/D) (β/D) (x/D) (y/D)) :
    P ∣ C * L.value α β x y := by
  obtain ⟨hm,_,ha,hb⟩ := (mem_divisors3 hp.ne_zero).mp hd
  obtain ⟨hn,he,_⟩ := div_monic_of_mem_monicDivisors hp (mem_filter.mp hd).1
  obtain ⟨_,hf,_⟩ := div_monic_of_mem_monicDivisors hn hc
  have h : L.value α β x y = D^2*L.value (α/D) (β/D) (x/D) (y/D) := by
    have heq (a b u v : F[X]) : L.value (D*a) (D*b) (D*u) (D*v) = D^2*L.value a b u v :=
      by unfold Form.value;ring
    rw [← heq,EuclideanDomain.mul_div_cancel' hm.ne_zero ha,
      EuclideanDomain.mul_div_cancel' hm.ne_zero hb,EuclideanDomain.mul_div_cancel' hm.ne_zero hx,
      EuclideanDomain.mul_div_cancel' hm.ne_zero hy]
  obtain ⟨z,hz⟩ := hv
  refine ⟨D*z,?_⟩
  rw [h,hz]
  linear_combination D*z*he + D^2*z*hf

lemma piece_cap (hp : P.Monic) (hd : D ∈ divisors3 P α β) (hc : C ∈ monicDivisors (P/D))
    (hx : D ∣ x) (hy : D ∣ y) :
    ‖piece L (P/D) (α/D) (β/D) C (x/D) (y/D)‖ ≤ soft L P C α β x y := by
  rw [piece,Form.hit]
  split
  · rename_i hh
    rw [mul_one,norm_div,norm_pow,Complex.norm_natCast,soft,ite_eq_left (coarse L hp hd hc hx hy hh)]
    exact div_le_div_of_nonneg_right (norm_moebius_le_one _) (by positivity)
  · rw [mul_zero,norm_zero]
    exact soft_nonneg ..

lemma layer_cap (hp : P.Monic) (hd : D ∈ divisors3 P α β) (x y : F[X]) :
    ‖layer L P α β D x y‖ ≤ scale P α β *
      ∑ C ∈ monicDivisors (P/D), soft L P C α β x y := by
  rw [layer,dilate]
  split
  · rename_i hh
    rw [norm_mul,norm_pow,Complex.norm_natCast,part]
    obtain ⟨_,hv⟩ := (mem_divisors3 hp.ne_zero).mp hd
    have hb := natDegree_le_of_dvd (dvd_common.mpr hv) (common_monic hp α β).ne_zero
    refine mul_le_mul (pow_le_pow_right₀ (Nat.one_le_cast.mpr Fintype.card_pos) hb)
      ((norm_sum_le _ _).trans ?_) (norm_nonneg _) (scale_pos _ _ _).le
    exact sum_le_sum fun _ hc => piece_cap L hp hd hc hh.1 hh.2
  · rw [mul_zero,norm_zero]
    exact mul_nonneg (scale_pos _ _ _).le (sum_nonneg fun _ _ => soft_nonneg ..)

lemma coefficient_cap (hp : P.Monic) (α β x y : F[X]) :
    ‖coefficient L P α β x y‖ ≤ scale P α β *
      ∑ D ∈ monicDivisors P, ∑ C ∈ monicDivisors (P/D), soft L P C α β x y := by
  rw [mul_sum,coefficient]
  refine le_trans (norm_sum_le _ _) ((sum_le_sum (fun _ hd => layer_cap L hp hd x y)).trans ?_)
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ =>
    mul_nonneg (scale_pos _ _ _).le (sum_nonneg fun _ _ => soft_nonneg ..))

theorem coefficient_point (ht : lossAt F N K) (hp : P.Monic) (hn : P.natDegree ≤ N)
    (α β x y : F[X]) :
    ‖coefficient L P α β x y‖ ≤ scale P α β * (K:ℝ)^2 := by
  apply le_trans (coefficient_cap L hp α β x y)
  apply mul_le_mul_of_nonneg_left _ (scale_pos _ _ _).le
  simpa only [mul_one] using tau_pair ht hp hn (by norm_num : (0:ℝ) ≤ 1)
    (fun _ C => soft L P C α β x y) (fun _ _ _ _ => soft_le ..)


lemma rearrange {I J U W : Type} (s : Finset I) (t : Finset J)
    (r : Finset U) (b : U → Finset W) (f : I → J → U → W → ℝ) :
    (∑ i ∈ s, ∑ j ∈ t, ∑ u ∈ r, ∑ w ∈ b u, f i j u w) =
      ∑ u ∈ r, ∑ w ∈ b u, ∑ i ∈ s, ∑ j ∈ t, f i j u w := by
  simp_rw [sum_comm (s := t) (t := r)]
  rw [sum_comm (s := s) (t := r)]
  refine sum_congr rfl fun u _ => ?_
  simp_rw [sum_comm (s := t) (t := b u)]
  rw [sum_comm (s := s) (t := b u)]

theorem coefficient_fibre (ht : lossAt F N K) (ha : A.Monic) (hp : P.Monic)
    (hn : (A*P).natDegree ≤ N) (α β x y : F[X]) :
    (∑ u : V F P.natDegree, ∑ v : V F P.natDegree,
      ‖coefficient L (A*P) α β (x+A*u.val) (y+A*v.val)‖) ≤
      scale (A*P) α β * (K:ℝ)^4 * scale P A 0 * scale P L.S 0 *
        (Fintype.card F:ℝ)^P.natDegree := by
  have hn' := (natDegree_le_of_dvd (dvd_mul_left P A) (ha.mul hp).ne_zero).trans hn
  apply le_trans (sum_le_sum fun u _ => sum_le_sum fun v _ =>
    coefficient_cap L (ha.mul hp) α β (x+A*u.val) (y+A*v.val))
  simp only [← mul_sum]
  rw [rearrange _ _ _ (fun D => monicDivisors (A*P/D))
    (fun (u v : V F P.natDegree) _ C => soft L (A*P) C α β (x+A*u.val) (y+A*v.val))]
  apply le_trans (mul_le_mul_of_nonneg_left (tau_pair ht (ha.mul hp) hn (p :=
    (K:ℝ)^2 * (Fintype.card F:ℝ)^((common P A 0).natDegree+(common P L.S 0).natDegree) *
      (Fintype.card F:ℝ)^P.natDegree) (by positivity) _ ?_) (scale_pos _ _ _).le)
  · unfold scale
    rw [pow_add]
    exact le_of_eq (by ring)
  intro D hd C hc
  have hm := (div_monic_of_mem_monicDivisors (ha.mul hp) hd).1
  exact soft_fibre L ht hp hn' ha ((mem_monicDivisors_iff hm.ne_zero).mp hc).1 α β x y

end Reciprocal
end DswBreach.Switch
end
end

/- CrossFibre -/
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


namespace Reciprocal
variable (L : Form F[X]) {ψ : AddChar F ℂ} {α β : F[X]}

open FruitG1.Collapse OddTwin.Char3Prop26Final
variable {N : ℕ}

abbrev Pair (P Q : F[X]) := V F P.natDegree × V F Q.natDegree

variable {Q : F[X]}
def crossing (A B : F[X]) (w : Pair P Q) := B*w.1.val-A*w.2.val

def thin (A B : F[X]) (H : Finset (Pair P Q)) (i : ℕ) :=
  ∀ u ∈ H, ∀ v ∈ H, crossing A B u - crossing A B v ∈ V F i

lemma small_image {ι : Type} {s : Finset ι} {f : ι → F[X]}
    (h : ∀ u ∈ s, ∀ v ∈ s, f u-f v ∈ V F i) :
    (s.image f).card ≤ Fintype.card F ^ i := by
  rcases s.eq_empty_or_nonempty with he|⟨v,hv⟩
  · simp [he]
  apply le_trans (b := (univ.image (fun w : V F i => w.val+f v)).card)
  · apply card_le_card
    intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨⟨_,h u hu v hv⟩,mem_univ _,sub_add_cancel _ _⟩
  simpa only [card_univ,card_V] using
    (card_image_le (s := univ) (f := fun w : V F i => w.val+f v))

def row (H : Finset (Pair P Q)) (A B x : F[X]) := H.filter fun w => crossing A B w = x

omit [Fintype F] in
lemma row_dvd {H : Finset (Pair P Q)} (hc : IsCoprime A B)
    {w v : Pair P Q} (hw : w ∈ row H A B x) (hv : v ∈ row H A B x) :
    A ∣ w.1.val - v.1.val := by
  have h := (mem_filter.mp hw).2.trans (mem_filter.mp hv).2.symm
  unfold crossing at h
  apply hc.dvd_of_dvd_mul_left
  refine ⟨w.2.val-v.2.val,?_⟩
  linear_combination h

omit [Fintype F] in
lemma row_inj (ha : A.Monic) (H : Finset (Pair P Q)) (B x : F[X]) :
    Set.InjOn Prod.fst (row H A B x : Set (Pair P Q)) := by
  intro w hw v hv he
  have h := (mem_filter.mp hw).2.trans (mem_filter.mp hv).2.symm
  rw [crossing,crossing,he] at h
  exact Prod.ext he (Subtype.ext (mul_left_cancel₀ ha.ne_zero (sub_right_inj.mp h)))

lemma row_sum (ha : A.Monic) (ht : R.Monic) (hc : IsCoprime A B)
    (H : Finset (Pair (A*R) Q)) (x : F[X]) {p : ℝ} (h0 : 0 ≤ p)
    (f : F[X] → ℝ) (hn : ∀ z, 0 ≤ f z)
    (he : ∀ z, (∑ u : V F R.natDegree, f (z+A*u.val)) ≤ p) :
    (∑ w ∈ row H A B x, f w.1.val) ≤ p := by
  rcases (row H A B x).eq_empty_or_nonempty with h|⟨v,hv⟩
  · rwa [h,sum_empty]
  have hn' : (A*R).natDegree = R.natDegree+A.natDegree := by rw [ha.natDegree_mul ht,add_comm]
  let g := digit ha hn' v.1.val
  have hsub : (row H A B x).image Prod.fst ⊆ univ.image g := by
    unfold g
    rw [digits_image]
    intro y hy
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
    exact mem_filter.mpr ⟨mem_univ _,row_dvd hc hw hv⟩
  apply le_trans (b := ∑ w ∈ (row H A B x).image Prod.fst, f w.val)
  · rw [sum_image (row_inj ha H B x)]
  apply le_trans (sum_le_sum_of_subset_of_nonneg hsub (f := fun w => f w.val)
    (fun _ _ _ => hn _))
  rw [sum_image (digit_inj ha hn' v.1.val).injOn]
  exact he (Polynomial.modByMonic v.1.val A)


lemma thin_sum (ha : A.Monic) (ht : R.Monic) (hc : IsCoprime A B)
    {H : Finset (Pair (A*R) Q)} (hh : thin A B H i) {p : ℝ} (h0 : 0 ≤ p)
    (f : F[X] → ℝ) (hn : ∀ z, 0 ≤ f z)
    (he : ∀ z, (∑ u : V F R.natDegree, f (z+A*u.val)) ≤ p) :
    (∑ w ∈ H, f w.1.val) ≤ (Fintype.card F:ℝ)^i*p := by
  rw [← sum_fiberwise_of_maps_to (g := crossing A B) (t := H.image (crossing A B))
    (fun _ hw => mem_image_of_mem _ hw)]
  apply le_trans (sum_le_card_nsmul _ _ _ (fun x _ => row_sum ha ht hc H x h0 f hn he))
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast small_image hh) h0

lemma thin_pair (ha : A.Monic) (ht : R.Monic) (hc : IsCoprime A B)
    {H W : Finset (Pair (A*R) Q)} (hh : thin A B H i) (hw : thin A B W j)
    {p : ℝ} (h0 : 0 ≤ p) (f : F[X] → F[X] → ℝ) (hn : ∀ x y, 0 ≤ f x y)
    (he : ∀ x y, (∑ u : V F R.natDegree, ∑ v : V F R.natDegree, f (x+A*u.val) (y+A*v.val)) ≤ p) :
    (∑ a ∈ H, ∑ b ∈ W, f a.1.val b.1.val) ≤ (Fintype.card F:ℝ)^(i+j)*p := by
  rw [pow_add,mul_assoc]
  apply thin_sum ha ht hc hh (by positivity) (fun x => ∑ b ∈ W, f x b.1.val)
    (fun _ => sum_nonneg fun _ _ => hn ..)
  intro x
  rw [sum_comm]
  apply thin_sum ha ht hc hw h0 (fun y => ∑ u : V F R.natDegree, f (x+A*u.val) y)
    (fun _ => sum_nonneg fun _ _ => hn ..)
  intro y
  rw [sum_comm]
  exact he _ _

def price (K i j : ℕ) (A R α β γ δ B : F[X]) :=
  (Fintype.card F:ℝ)^(i+j+R.natDegree) * (K:ℝ)^6 * scale R A 0 * scale R L.S 0 *
    scale (A*R) α β * scale (B*R) γ δ

theorem cross_fibre (hk : lossAt F N K) (ha : A.Monic) (hb : B.Monic) (ht : R.Monic)
    (hc : IsCoprime A B) (hn : (A*R).natDegree ≤ N) (hm : (B*R).natDegree ≤ N)
    {H W : Finset (Pair (A*R) (B*R))} (hh : thin A B H i) (hw : thin A B W j)
    (α β γ δ : F[X]) :
    (∑ a ∈ H, ∑ b ∈ W, ‖coefficient L (A*R) α β a.1.val b.1.val‖ *
      ‖coefficient L (B*R) γ δ a.2.val b.2.val‖) ≤ price L K i j A R α β γ δ B := by
  apply le_trans (sum_le_sum fun a _ => sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_left (coefficient_point L hk (hb.mul ht) hm γ δ a.2.val b.2.val)
      (norm_nonneg (coefficient L (A*R) α β a.1.val b.1.val)))
  simp only [← sum_mul]
  apply le_trans (mul_le_mul_of_nonneg_right (thin_pair ha ht hc hh hw (by unfold scale;positivity)
    (fun x y => ‖coefficient L (A*R) α β x y‖) (fun _ _ => norm_nonneg _)
    (coefficient_fibre L hk ha ht hn α β)) (by unfold scale;positivity))
  rw [price,pow_add]
  exact le_of_eq (by ring)

end Reciprocal
end DswBreach.Switch
end
end

/- Equalizer -/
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


namespace Reciprocal
variable (L : Form F[X]) {ψ : AddChar F ℂ} {α β : F[X]}

open FruitG1.Collapse OddTwin.Char3Prop26Final
variable {N : ℕ}

abbrev Phase (F : Type) [Field F] (i : ℕ) := AddChar (V F i) ℂ

def wave (ψ : AddChar F ℂ) (i : ℕ) (P x : F[X]) : Phase F i :=
  ψ.compAddMonoidHom
    { toFun := fun a => residueCoeff F P (x*a.val)
      map_zero' := by simp [residueCoeff_zero]
      map_add' := fun a b => by
        change residueCoeff F P (x*(a.val+b.val)) = _
        rw [mul_add,residueCoeff_add] }

lemma ortho (φ χ : Phase F i) :
    (∑ a, φ a * conj (χ a)) =
      if φ = χ then (Fintype.card F : ℂ)^i else 0 := by
  have h (a : V F i) : φ a * conj (χ a) = (φ/χ) a := by
    rw [AddChar.div_apply,AddChar.map_neg_eq_conj]
  simp_rw [h]
  rw [AddChar.sum_eq_ite,card_V,Nat.cast_pow]
  split_ifs with h k k
  · rfl
  · exact False.elim (k (div_eq_one.mp (h.trans AddChar.one_eq_zero.symm)))
  · exact False.elim (h ((div_eq_one.mpr k).trans AddChar.one_eq_zero))
  · rfl

omit [Fintype F] in
lemma wave_eq (ψ : AddChar F ℂ) (P x : F[X]) (a : V F i) :
    wave ψ i P x a = residueChar F ψ P (x*a.val) := rfl

omit [Fintype F] in
lemma cross_eq (ha : A.Monic) (hb : B.Monic) (hr : R.Monic)
    (ψ : AddChar F ℂ) (i : ℕ) (x y : F[X]) :
    wave ψ i (A*R) x / wave ψ i (B*R) y =
      wave ψ i (A*B*R) (B*x-A*y) := by
  ext v
  rw [AddChar.div_apply,wave_eq,wave_eq,wave_eq,Submodule.coe_neg,
    sub_mul,sub_eq_add_neg,residueChar_add]
  congr 1
  · rw [show A*B*R = B*(A*R) by ring,mul_assoc B,char_scale ψ hb (ha.mul hr)]
  · rw [mul_assoc A B R,mul_assoc A y,← mul_neg,char_scale ψ ha (hb.mul hr),mul_neg]

omit [Fintype F] in
lemma wave_diff (ψ : AddChar F ℂ) (P x y : F[X]) :
    wave ψ i P x / wave ψ i P y = wave ψ i P (x-y) := by
  ext v
  rw [AddChar.div_apply,wave_eq,wave_eq,wave_eq,Submodule.coe_neg,
    sub_mul,sub_eq_add_neg,residueChar_add,mul_neg]

lemma small_of_one (hp : P.Monic) (hψ : ψ ≠ 1) (hx : x ∈ V F P.natDegree)
    (he : wave ψ i P x = 1) : x ∈ V F (P.natDegree-i) := by
  let m := min i P.natDegree
  have hm : m ≤ P.natDegree := min_le_right ..
  have hu (a : V F m) : residueChar F ψ P (x*a.val) = 1 := by
    change wave ψ i P x (⟨a.val,LT_mono (min_le_left ..) a.property⟩ : V F i) = _
    rw [he]
    rfl
  have h1 := sum_V_residueChar_mul_eq_ite hm hψ hp rfl x
  simp only [hu,sum_const,card_univ,card_V,nsmul_eq_mul,Nat.cast_pow,mul_one] at h1
  rw [(modByMonic_eq_self_iff hp).mpr (by
    rw [degree_eq_natDegree hp.ne_zero]; exact mem_degreeLT.mp hx)] at h1
  have hq : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hm' : P.natDegree-m = P.natDegree-i := by unfold m;omega
  rw [hm'] at h1
  by_contra h
  rw [ite_eq_right h] at h1
  exact pow_ne_zero _ hq h1


variable {Q : F[X]}
def aligned (ψ : AddChar F ℂ) (P Q : F[X]) (φ χ : Phase F i) :=
  (univ : Finset (Pair P Q)).filter fun w =>
    φ * wave ψ i P w.1.val = χ * wave ψ i Q w.2.val

lemma wave_at (ha : A.Monic) (hb : B.Monic) (hr : R.Monic) {φ χ : Phase F i}
    {w : Pair (A*R) (B*R)} (hw : w ∈ aligned ψ (A*R) (B*R) φ χ) :
    wave ψ i (A*B*R) (crossing A B w) = χ/φ := by
  rw [crossing,← cross_eq ha hb hr,div_eq_div_iff_mul_eq_mul,mul_comm _ φ]
  exact (mem_filter.mp hw).2

omit [Fintype F] in
lemma crossing_mem (ha : A.Monic) (hb : B.Monic) (hr : R.Monic)
    (w : Pair (A*R) (B*R)) : crossing A B w ∈ V F (A*B*R).natDegree := by
  apply Submodule.sub_mem
  · rw [show (A*B*R).natDegree = (A*R).natDegree+B.natDegree by
      rw [show A*B*R = A*R*B by ring,(ha.mul hr).natDegree_mul hb]]
    exact (mul_lt_iff hb.ne_zero _ _).mpr w.1.property
  · rw [show (A*B*R).natDegree = (B*R).natDegree+A.natDegree by
      rw [show A*B*R = B*R*A by ring,(hb.mul hr).natDegree_mul ha]]
    exact (mul_lt_iff ha.ne_zero _ _).mpr w.2.property

lemma aligned_thin (ha : A.Monic) (hb : B.Monic) (hr : R.Monic) (hψ : ψ ≠ 1)
    (φ χ : Phase F i) :
    thin A B (aligned ψ (A*R) (B*R) φ χ) ((A*B*R).natDegree-i) := by
  intro u hu v hv
  apply small_of_one ((ha.mul hb).mul hr) hψ ((V F _).sub_mem
    (crossing_mem ha hb hr u) (crossing_mem ha hb hr v))
  rw [← wave_diff,wave_at ha hb hr hu,wave_at ha hb hr hv,div_self']

end Reciprocal
end DswBreach.Switch
end
end

/- WavePacket -/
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


namespace Reciprocal
variable (L : Form F[X]) {ψ : AddChar F ℂ} {α β : F[X]}

open FruitG1.Collapse OddTwin.Char3Prop26Final
variable {N : ℕ}

variable {Q : F[X]}
def pairing (f g : V F i → V F j → ℂ) :=
  ∑ a, ∑ b, f a b * conj (g a b)

def atom (ψ : AddChar F ℂ) (P α β c d x y : F[X]) :=
  coefficient L P α β x y * residueChar F ψ P (c*x+d*y)

def packet (ψ : AddChar F ℂ) (P α β c d : F[X]) (φ : Phase F i) (χ : Phase F j)
    (a : V F i) (b : V F j) :=
  ∑ x : V F P.natDegree, ∑ y : V F P.natDegree,
    atom L ψ P α β c d x.val y.val * (φ * wave ψ i P x.val) a * (χ * wave ψ j P y.val) b

lemma packet_eq (hp : P.Monic) (hψ : ψ ≠ 1) (α β c d : F[X])
    (φ : Phase F i) (χ : Phase F j) (a : V F i) (b : V F j) :
    packet L ψ P α β c d φ χ a b = φ a * χ b *
      L.deltaSum ψ P (c+a.val) (d+b.val) α β := by
  rw [fourier L hp hψ,integral,packet]
  simp only [mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  change atom L ψ P α β c d x.val y.val * (φ a * wave ψ i P x.val a) *
    (χ b * wave ψ j P y.val b) = _
  rw [atom,wave_eq,wave_eq,mul_comm x.val,mul_comm y.val]
  simp only [add_mul,residueChar_add]
  ring

lemma atom_norm (ψ : AddChar F ℂ) (P α β c d x y : F[X]) :
    ‖atom L ψ P α β c d x y‖ = ‖coefficient L P α β x y‖ := by
  rw [atom,norm_mul,Quad.char_norm,mul_one]

lemma atom_pair (x y : ℂ) (φ φ' : Phase F i) (χ χ' : Phase F j) :
    pairing (fun a b => x * φ a * χ b) (fun a b => y * φ' a * χ' b) =
      if φ = φ' ∧ χ = χ' then
        x * conj y * (Fintype.card F:ℂ)^(i+j) else 0 := by
  have h : pairing (fun a b => x * φ a * χ b) (fun a b => y * φ' a * χ' b) =
      x * conj y * (∑ a, φ a * conj (φ' a)) * (∑ b, χ b * conj (χ' b)) := by
    rw [pairing,mul_sum (s := (univ : Finset (V F i))),sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun b _ => by simp only [map_mul];ring
  rw [h,ortho,ortho,pow_add]
  by_cases hφ : φ = φ' <;> by_cases hχ : χ = χ' <;> simp [hφ,hχ,mul_assoc]

section
variable {I₁ J₁ I₂ J₂ : Type} [Fintype I₁] [Fintype J₁] [Fintype I₂] [Fintype J₂]

lemma pair_sum (f : I₁ → J₁ → V F i → V F j → ℂ) (g : I₂ → J₂ → V F i → V F j → ℂ) :
    pairing (fun a b => ∑ x, ∑ y, f x y a b) (fun a b => ∑ z, ∑ w, g z w a b) =
      ∑ u : I₁ × I₂, ∑ v : J₁ × J₂, pairing (f u.1 v.1) (g u.2 v.2) := by
  simp only [pairing,map_sum,Fintype.sum_prod_type]
  simp only [sum_mul]
  simp only [mul_sum]
  simp_rw [sum_comm (s := (univ : Finset (V F j))) (t := (univ : Finset I₁))]
  rw [sum_comm (s := (univ : Finset (V F i))) (t := (univ : Finset I₁))]
  refine sum_congr rfl fun x _ => ?_
  simp_rw [sum_comm (s := (univ : Finset J₁)) (t := (univ : Finset I₂)),
    sum_comm (s := (univ : Finset (V F j))) (t := (univ : Finset I₂))]
  rw [sum_comm (s := (univ : Finset (V F i))) (t := (univ : Finset I₂))]
  refine sum_congr rfl fun z _ => ?_
  simp_rw [sum_comm (s := (univ : Finset (V F j))) (t := (univ : Finset J₁))]
  rw [sum_comm (s := (univ : Finset (V F i))) (t := (univ : Finset J₁))]
  refine sum_congr rfl fun y _ => ?_
  simp_rw [sum_comm (s := (univ : Finset (V F j))) (t := (univ : Finset J₂))]
  rw [sum_comm (s := (univ : Finset (V F i))) (t := (univ : Finset J₂))]

end

theorem packet_pair (ψ : AddChar F ℂ) (P Q α β γ δ c d e f : F[X])
    (φ φ' : Phase F i) (χ χ' : Phase F j) :
    pairing (packet L ψ P α β c d φ χ) (packet L ψ Q γ δ e f φ' χ') =
      (∑ u ∈ aligned ψ P Q φ φ', ∑ v ∈ aligned ψ P Q χ χ',
        atom L ψ P α β c d u.1.val v.1.val * conj (atom L ψ Q γ δ e f u.2.val v.2.val)) *
          (Fintype.card F:ℂ)^(i+j) := by
  unfold packet aligned
  rw [pair_sum (fun (x y : V F P.natDegree) a b =>
      atom L ψ P α β c d x.val y.val * (φ * wave ψ i P x.val) a * (χ * wave ψ j P y.val) b)
    (fun (x y : V F Q.natDegree) a b =>
      atom L ψ Q γ δ e f x.val y.val * (φ' * wave ψ i Q x.val) a * (χ' * wave ψ j Q y.val) b)]
  simp only [atom_pair,sum_mul,sum_filter]
  refine sum_congr rfl fun u _ => ?_
  by_cases h : φ * wave ψ i P u.1.val = φ' * wave ψ i Q u.2.val
  · simp only [h,true_and,↓reduceIte,sum_mul,ite_mul,zero_mul]
  · simp [h]

theorem packet_norm (hk : lossAt F N K) (ha : A.Monic) (hb : B.Monic) (hr : R.Monic)
    (hc : IsCoprime A B) (hn : (A*R).natDegree ≤ N) (hm : (B*R).natDegree ≤ N)
    (hψ : ψ ≠ 1) (α β γ δ c d e f : F[X]) (φ φ' : Phase F i) (χ χ' : Phase F j) :
    ‖pairing (packet L ψ (A*R) α β c d φ χ) (packet L ψ (B*R) γ δ e f φ' χ')‖ ≤
      price L K ((A*B*R).natDegree-i) ((A*B*R).natDegree-j) A R α β γ δ B *
        (Fintype.card F:ℝ)^(i+j) := by
  rw [packet_pair,norm_mul,norm_pow,Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply le_trans _ (cross_fibre L hk ha hb hr hc hn hm (aligned_thin ha hb hr hψ φ φ')
    (aligned_thin ha hb hr hψ χ χ') α β γ δ)
  apply le_trans (norm_sum_le _ _)
  refine sum_le_sum fun u _ => (norm_sum_le _ _).trans ?_
  refine sum_le_sum fun v _ => ?_
  rw [norm_mul,RCLike.norm_conj,atom_norm,atom_norm]

end Reciprocal
end DswBreach.Switch
end
end

/- Aliases -/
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


namespace Reciprocal
variable (L : Form F[X]) {ψ : AddChar F ℂ} {α β : F[X]}

open FruitG1.Collapse OddTwin.Char3Prop26Final
variable {N : ℕ}

def remD (P D : F[X]) (w : V F P.natDegree) :=
  Polynomial.modByMonic (D*w.val) P

omit [Fintype F] in
lemma remD_spec (P D : F[X]) (w : V F P.natDegree) : P ∣ remD P D w - D*w.val :=
  dvd_modByMonic_sub _ _

omit [Fintype F] in
lemma remD_common (w : V F P.natDegree) (hw : C ∣ w.val) (D : F[X]) :
    common P (D*C) 0 ∣ remD P D w := by
  obtain ⟨hd,hm,_⟩ := dvd_common.mp (dvd_refl (common P (D*C) 0))
  simpa using dvd_add (hd.trans (remD_spec P D w)) (hm.trans (mul_dvd_mul_left D hw))

omit [Fintype F] in
lemma remD_diff (hp : P.Monic) {u v : V F P.natDegree} (hu : C ∣ u.val) (hv : C ∣ v.val)
    (h : remD P D u = remD P D v) :
    C * (P/common P (D*C) 0) ∣ u.val-v.val := by
  have h1 := dvd_sub (remD_spec P D v) (remD_spec P D u)
  rw [h,sub_sub_sub_cancel_left,← mul_sub] at h1
  obtain ⟨t,ht⟩ := dvd_sub hu hv
  rw [ht,← mul_assoc] at h1
  rw [ht]
  exact mul_dvd_mul_left C (common_class hp h1 (by simp))

lemma alias_set (hp : P.Monic) (hc : C.Monic) (hv : C ∣ P)
    {H : Finset (V F P.natDegree)}
    (hw : ∀ w ∈ H, C ∣ w.val ∧ remD P D w ∈ V F i)
    (hi : (common P (D*C) 0).natDegree ≤ i) :
    H.card * Fintype.card F ^ C.natDegree ≤ Fintype.card F ^ i := by
  let Z := common P (D*C) 0
  have hz : Z.Monic := common_monic hp _ _
  have hC : C ∣ Z := dvd_common.mpr ⟨hv,dvd_mul_left C D,dvd_zero _⟩
  have hcz := natDegree_le_of_dvd hC hz.ne_zero
  obtain ⟨he,hh,_⟩ := div_monic_of_mem_monicDivisors hp (mem_filter.mp (common_mem hp (D*C) 0)).1
  change (P/Z).Monic at he
  change Z*(P/Z) = P at hh
  have hdeg : Z.natDegree+(P/Z).natDegree = P.natDegree := by rw [← hz.natDegree_mul he,hh]
  have hdeg' := hc.natDegree_mul he
  have hH : (H.image (remD P D)).card ≤ Fintype.card F ^ (i-Z.natDegree) := by
    apply le_trans (b := ((univ : Finset (V F i)).filter fun v => Z ∣ v.val).card) _
      (multiple_count hz hi _)
    let f (x : F[X]) : V F i := if h : x ∈ V F i then ⟨x,h⟩ else 0
    have hf (x) (hx : x ∈ H.image (remD P D)) : (f x).val = x ∧ Z ∣ x := by
      obtain ⟨w,h,rfl⟩ := mem_image.mp hx
      exact ⟨by simp [f,(hw w h).2],remD_common w (hw w h).1 D⟩
    refine card_le_card_of_injOn f ?_ ?_
    · exact fun x hx => mem_filter.mpr ⟨mem_univ _,(hf x hx).1.symm ▸ (hf x hx).2⟩
    · exact fun x hx y hy h => (hf x hx).1.symm.trans
        ((congrArg Subtype.val h).trans (hf y hy).1)
  have hL (x) (_ : x ∈ H.image (remD P D)) :
      (H.filter fun u => remD P D u = x).card ≤ Fintype.card F^(Z.natDegree-C.natDegree) := by
    rw [show Z.natDegree-C.natDegree =
      P.natDegree - (C*(P/Z)).natDegree by omega]
    refine same_res_card (hc.mul he) (by omega : (C*(P/Z)).natDegree ≤ P.natDegree)
      id Function.injective_id.injOn ?_
    exact fun u hu v hv => remD_diff hp (hw u (mem_filter.mp hu).1).1
      (hw v (mem_filter.mp hv).1).1 ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)
  have h' := fibre_count H (H.image (remD P D)) (remD P D) _ (fun _ h => mem_image_of_mem _ h) hL
  apply le_trans (Nat.mul_le_mul_right _ (h'.trans (Nat.mul_le_mul_right _ hH)))
  change Z.natDegree ≤ i at hi
  rw [← pow_add,← pow_add,show i-Z.natDegree+(Z.natDegree-C.natDegree)+C.natDegree=i by omega]


def slots (P D : F[X]) (i : ℕ) :=
  (univ : Finset (V F P.natDegree)).filter fun w => remD P D w ∈ V F i

def active (P D : F[X]) (i : ℕ) :=
  (slots P D i).filter fun w => remD P D w ≠ 0

lemma slots_card (hp : P.Monic) (hd : D.Monic) (i : ℕ) :
    ((slots P D i).card:ℝ) ≤ (Fintype.card F:ℝ)^max i D.natDegree := by
  have hi : (common P (D*1) 0).natDegree ≤ max i D.natDegree := by
    rw [mul_one]
    exact (natDegree_le_of_dvd (dvd_common.mp (dvd_refl (common P D 0))).2.1
      hd.ne_zero).trans (le_max_right ..)
  have h := alias_set hp monic_one (one_dvd P) (H := slots P D i)
    (fun w hw => ⟨one_dvd _,LT_mono (le_max_left ..) (mem_filter.mp hw).2⟩) hi
  rw [natDegree_one,pow_zero,mul_one] at h
  exact_mod_cast h

lemma active_div (hp : P.Monic) (hc : C ∈ monicDivisors P) (D : F[X]) (i : ℕ) :
    (((active P D i).filter fun w => C ∣ w.val).card:ℝ) *
      (Fintype.card F:ℝ)^C.natDegree ≤ (Fintype.card F:ℝ)^i := by
  obtain ⟨hm,hv⟩ := (mem_monicDivisors_iff hp.ne_zero).mp hc
  let H := (active P D i).filter fun w => C ∣ w.val
  have hw (w) (h : w ∈ H) : C ∣ w.val ∧ remD P D w ∈ V F i :=
    ⟨(mem_filter.mp h).2,(mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).2⟩
  rcases H.eq_empty_or_nonempty with h|⟨w,h⟩
  · change (H.card:ℝ) * _ ≤ _
    rw [h,card_empty,Nat.cast_zero,zero_mul]
    positivity
  have h0 := (mem_filter.mp (mem_filter.mp h).1).2
  have he := mem_degreeLT.mp (hw w h).2
  rw [← natDegree_lt_iff_degree_lt h0] at he
  have hi := (natDegree_le_of_dvd (remD_common w (hw w h).1 D) h0).trans he.le
  exact_mod_cast alias_set hp hm hv hw hi

lemma scale_one (hp : P.Monic) (x y : F[X]) :
    scale P x y ≤ ∑ C ∈ monicDivisors P,
      if C ∣ x then (Fintype.card F:ℝ)^C.natDegree else 0 := by
  have hm := common_mem hp x y
  apply le_trans _ (single_le_sum (f := fun C : F[X] =>
    if C ∣ x then (Fintype.card F:ℝ)^C.natDegree else 0)
      (fun _ _ => by split <;> positivity) (mem_filter.mp hm).1)
  rw [ite_eq_left (mem_filter.mp hm).2.1,scale]

lemma scale_symm (hp : P.Monic) (x y : F[X]) : scale P x y = scale P y x := by
  have h (a b : F[X]) : common P a b ∣ common P b a := by
    obtain ⟨hv,ha,hb⟩ := dvd_common.mp (dvd_refl (common P a b))
    exact dvd_common.mpr ⟨hv,hb,ha⟩
  have h1 := natDegree_le_of_dvd (h x y) (common_monic hp y x).ne_zero
  have h2 := natDegree_le_of_dvd (h y x) (common_monic hp x y).ne_zero
  rw [scale,scale,le_antisymm h1 h2]

lemma active_sum (hk : lossAt F N K) (hp : P.Monic) (hn : P.natDegree ≤ N)
    (D y : F[X]) (i : ℕ) :
    (∑ w ∈ active P D i, scale P w.val y) ≤ (K:ℝ) * (Fintype.card F:ℝ)^i := by
  apply le_trans (sum_le_sum fun w _ => scale_one hp w.val y)
  rw [sum_comm]
  have h : ((monicDivisors P).card : ℝ) ≤ K := by exact_mod_cast hk P hp.ne_zero hn
  apply le_trans _ (mul_le_mul_of_nonneg_right h (by positivity))
  rw [← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun C hc => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact active_div hp hc D i


def window (P D : F[X]) (i j : ℕ) :=
  (slots P D i ×ˢ slots P D j).filter fun w => remD P D w.1 ≠ 0 ∨ remD P D w.2 ≠ 0

lemma window_cover (P D : F[X]) (i j : ℕ) :
    window P D i j ⊆ (active P D i ×ˢ slots P D j) ∪ (slots P D i ×ˢ active P D j) := by
  intro w hw
  obtain ⟨ha,hb⟩ := mem_filter.mp hw
  obtain ⟨hx,hy⟩ := mem_product.mp ha
  rcases hb with h|h
  · exact mem_union_left _ (mem_product.mpr ⟨mem_filter.mpr ⟨hx,h⟩,hy⟩)
  exact mem_union_right _ (mem_product.mpr ⟨hx,mem_filter.mpr ⟨hy,h⟩⟩)

lemma active_pair (hk : lossAt F N K) (hp : P.Monic) (hn : P.natDegree ≤ N)
    (hd : D.Monic) (i j : ℕ) :
    (∑ x ∈ active P D i, ∑ y ∈ slots P D j, scale P x.val y.val) ≤
      (K:ℝ) * (Fintype.card F:ℝ)^(i+max j D.natDegree) := by
  rw [sum_comm]
  apply le_trans (sum_le_card_nsmul _ _ _ (fun y _ => active_sum hk hp hn D y.val i))
  rw [nsmul_eq_mul,pow_add,← mul_assoc (K:ℝ),mul_comm _ ((Fintype.card F:ℝ)^max j D.natDegree)]
  exact mul_le_mul_of_nonneg_right (slots_card hp hd j) (by positivity)

lemma window_sum (hk : lossAt F N K) (hp : P.Monic) (hn : P.natDegree ≤ N)
    (hd : D.Monic) (i j : ℕ) :
    (∑ w ∈ window P D i j, scale P w.1.val w.2.val) ≤
      2*(K:ℝ) * (Fintype.card F:ℝ)^(max (i+max j D.natDegree) (j+max i D.natDegree)) := by
  have hn' (w : Pair P P) : 0 ≤ scale P w.1.val w.2.val := (scale_pos ..).le
  apply le_trans (sum_le_sum_of_subset_of_nonneg (window_cover P D i j)
    (fun w _ _ => hn' w))
  have hu (s t : Finset (Pair P P)) :
      (∑ w ∈ s ∪ t, scale P w.1.val w.2.val) ≤
        (∑ w ∈ s, scale P w.1.val w.2.val) + ∑ w ∈ t, scale P w.1.val w.2.val := by
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun w _ => hn' w)
  apply le_trans (hu _ _)
  rw [sum_product,sum_product]
  have hq : (1:ℝ) ≤ Fintype.card F := Nat.one_le_cast.mpr Fintype.card_pos
  rw [two_mul,add_mul]
  refine add_le_add ((active_pair hk hp hn hd i j).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq (le_max_left ..)) (by positivity))) ?_
  rw [sum_comm]
  apply le_trans _ ((active_pair hk hp hn hd j i).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq (le_max_right ..)) (by positivity)))
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => (scale_symm hp _ _).le

end Reciprocal
end DswBreach.Switch
end
end

/- DualBox -/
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


namespace Reciprocal
variable (L : Form F[X]) {ψ : AddChar F ℂ} {α β : F[X]}

open FruitG1.Collapse OddTwin.Char3Prop26Final
variable {N : ℕ}

lemma swap {I₁ J₁ I₂ J₂ : Type} (H : Finset I₁) (W : Finset J₁) (U : Finset I₂)
    (Z : Finset J₂) (f : I₁ → J₁ → I₂ → J₂ → ℂ) :
    (∑ x ∈ H, ∑ y ∈ W, ∑ u ∈ U, ∑ v ∈ Z, f x y u v) =
      ∑ u ∈ U, ∑ v ∈ Z, ∑ x ∈ H, ∑ y ∈ W, f x y u v := by
  simp_rw [sum_comm (s := W) (t := U)]
  rw [sum_comm (s := H) (t := U)]
  refine sum_congr rfl fun u _ => ?_
  simp_rw [sum_comm (s := W) (t := Z)]
  rw [sum_comm (s := H) (t := Z)]

def expo (ψ : AddChar F ℂ) (P x y α β : F[X]) :=
  residueChar F ψ P (-(α*x)) * residueChar F ψ P (-(β*y))

lemma delta_expand (ψ : AddChar F ℂ) (P a b x y α β : F[X]) :
    L.deltaSum ψ P a b α β * expo ψ P x y α β =
    ∑ u : V F P.natDegree, ∑ v : V F P.natDegree, L.hit P a b u.val v.val *
      residueChar F ψ P (α*(u.val-x)) * residueChar F ψ P (β*(v.val-y)) := by
  simp only [Form.deltaSum,sum_mul,expo]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  rw [Form.hit]
  simp only [sub_eq_add_neg,mul_add,mul_neg,residueChar_add]
  split <;> ring

omit [Fintype F] in
lemma exact_class (hp : P.Monic) (x : F[X]) (u : V F P.natDegree) :
    P ∣ u.val-x ↔ u = reduce hp x := by
  have h := reduce_spec hp x
  exact ⟨fun h' => small_eq (by simpa using dvd_sub h' h),fun he => he ▸ h⟩

theorem invert (hp : P.Monic) (hψ : ψ ≠ 1) (a b x y : F[X]) :
    (∑ α : V F P.natDegree, ∑ β : V F P.natDegree,
      L.deltaSum ψ P a b α.val β.val * expo ψ P x y α.val β.val) =
      (Fintype.card F:ℂ)^(P.natDegree+P.natDegree) * L.hit P a b x y := by
  simp_rw [delta_expand]
  rw [swap]
  have hh : P ∈ M F P.natDegree := ⟨hp,rfl⟩
  have hv (u v : V F P.natDegree) :
      (∑ α : V F P.natDegree, ∑ β : V F P.natDegree, L.hit P a b u.val v.val *
        residueChar F ψ P (α.val*(u.val-x)) * residueChar F ψ P (β.val*(v.val-y))) =
      if u = reduce hp x then if v = reduce hp y then
        (Fintype.card F:ℂ)^(P.natDegree+P.natDegree)*L.hit P a b u.val v.val else 0 else 0 := by
    simp_rw [← mul_sum,← sum_mul,← mul_sum,sum_V_residueChar_eq_ite ψ hψ hh,
      exact_class hp]
    rw [pow_add]
    split_ifs <;> ring
  simp_rw [hv]
  simp only [sum_ite_irrel,sum_ite_eq',mem_univ,↓reduceIte,sum_const_zero]
  rw [L.hit_period (reduce_spec hp x) (reduce_spec hp y)]


def short (ψ : AddChar F ℂ) (P D α E : F[X]) (x : F[X]) :=
  residueChar F ψ P (-(α*(E+D*x)))

lemma short_sum (hp : P.Monic) (hψ : ψ ≠ 1) (hi : i ≤ P.natDegree) (D E : F[X])
    (α : V F P.natDegree) :
    (∑ x : V F i, short ψ P D α.val E x.val) =
      if α ∈ slots P D (P.natDegree-i) then
        (Fintype.card F:ℂ)^i * residueChar F ψ P (-(α.val*E)) else 0 := by
  have he (x : V F i) : short ψ P D α.val E x.val =
      residueChar F ψ P (D*α.val*((Equiv.neg _) x).val) * residueChar F ψ P (-(α.val*E)) := by
    rw [short,Equiv.neg_apply,Submodule.coe_neg,← residueChar_add]
    congr 1
    ring
  simp_rw [he]
  rw [← sum_mul,Equiv.sum_comp (Equiv.neg (V F i))
    (fun x : V F i => residueChar F ψ P (D*α.val*x.val)),
    sum_V_residueChar_mul_eq_ite hi hψ hp rfl]
  have ha : α ∈ slots P D (P.natDegree-i) ↔
      Polynomial.modByMonic (D*α.val) P ∈ V F (P.natDegree-i) :=
    ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩
  simp only [ha,ite_mul,zero_mul]

lemma short_neg (hp : P.Monic) (hψ : ψ ≠ 1) (hi : i ≤ P.natDegree) (D E : F[X])
    (α : V F P.natDegree) :
    (∑ x : V F i, short ψ P (-D) α.val E x.val) =
      if α ∈ slots P D (P.natDegree-i) then
        (Fintype.card F:ℂ)^i * residueChar F ψ P (-(α.val*E)) else 0 := by
  rw [← short_sum hp hψ hi,← Equiv.sum_comp (Equiv.neg (V F i))
    (fun x : V F i => short ψ P D α.val E x.val)]
  simp [short]


def box (ψ : AddChar F ℂ) (P a b E Y α β : F[X]) :=
  L.deltaSum ψ P a b α β * expo ψ P E Y α β

def direct (P D a b E Y : F[X]) (i j : ℕ) :=
  ∑ x : V F i, ∑ y : V F j, L.hit P a b (E+D*x.val) (Y+ -D*y.val)

lemma inner_sum (hp : P.Monic) (hψ : ψ ≠ 1) (hi : i ≤ P.natDegree) (hj : j ≤ P.natDegree)
    (D a b E Y : F[X]) (α β : V F P.natDegree) :
    (∑ x : V F i, ∑ y : V F j, box L ψ P a b (E+D*x.val) (Y+ -D*y.val) α.val β.val) =
      if α ∈ slots P D (P.natDegree-i) then if β ∈ slots P D (P.natDegree-j) then
        (Fintype.card F:ℂ)^(i+j) * box L ψ P a b E Y α.val β.val else 0 else 0 := by
  have he (x : V F i) (y : V F j) :
      box L ψ P a b (E+D*x.val) (Y+ -D*y.val) α.val β.val =
        L.deltaSum ψ P a b α.val β.val * short ψ P D α.val E x.val *
          short ψ P (-D) β.val Y y.val := (mul_assoc ..).symm
  simp_rw [he,← mul_sum,← sum_mul,← mul_sum]
  rw [short_sum hp hψ hi,short_neg hp hψ hj,pow_add,box,expo]
  split_ifs <;> ring

def restrictedSum (ψ : AddChar F ℂ) (P D a b E Y : F[X]) (i j : ℕ) :=
  ∑ w ∈ slots P D i ×ˢ slots P D j, box L ψ P a b E Y w.1.val w.2.val

theorem transform (hp : P.Monic) (hψ : ψ ≠ 1) (hi : i ≤ P.natDegree) (hj : j ≤ P.natDegree)
    (D a b E Y : F[X]) :
    (Fintype.card F:ℂ)^(P.natDegree+P.natDegree) * direct L P D a b E Y i j =
      (Fintype.card F:ℂ)^(i+j) * restrictedSum L ψ P D a b E Y (P.natDegree-i) (P.natDegree-j) := by
  have h (x : V F i) (y : V F j) :
      (Fintype.card F:ℂ)^(P.natDegree+P.natDegree)*L.hit P a b (E+D*x.val) (Y+ -D*y.val) =
        ∑ α : V F P.natDegree, ∑ β : V F P.natDegree,
          box L ψ P a b (E+D*x.val) (Y+ -D*y.val) α.val β.val :=
    (invert L hp hψ _ _ _ _).symm
  rw [direct]
  simp only [mul_sum,h]
  rw [swap,restrictedSum,sum_product]
  simp only [inner_sum L hp hψ hi hj,mul_sum,sum_ite_irrel,sum_const_zero]
  have hg {ι : Type} [Fintype ι] [DecidableEq ι] (s : Finset ι) (f : ι → ℂ) :
      (∑ x, if x ∈ s then f x else 0) = ∑ x ∈ s, f x := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  simp_rw [hg]

end Reciprocal
end DswBreach.Switch
end
end

/- CenteredBox -/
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


namespace Reciprocal
variable (L : Form F[X]) {ψ : AddChar F ℂ} {α β : F[X]}

open FruitG1.Collapse OddTwin.Char3Prop26Final
variable {N : ℕ}

lemma zero_slot {v : V F P.natDegree} :
    v ∈ slots P D 0 ↔ remD P D v = 0 :=
  ⟨fun h => (mem_V_zero_iff F).mp (mem_filter.mp h).2,
    fun h => mem_filter.mpr ⟨mem_univ _,(mem_V_zero_iff F).mpr h⟩⟩

lemma zero_inc (P D : F[X]) (i : ℕ) : slots P D 0 ⊆ slots P D i := by
  intro v hv
  exact mem_filter.mpr ⟨mem_univ _,by rw [zero_slot.mp hv];exact Submodule.zero_mem _⟩

lemma window_diff (P D : F[X]) (i j : ℕ) :
    window P D i j = (slots P D i ×ˢ slots P D j) \ (slots P D 0 ×ˢ slots P D 0) := by
  ext w
  rw [window,mem_filter,mem_sdiff,mem_product,mem_product,zero_slot,zero_slot]
  tauto

def off (ψ : AddChar F ℂ) (P D a b E Y : F[X]) (i j : ℕ) :=
  ∑ w ∈ window P D i j, box L ψ P a b E Y w.1.val w.2.val

lemma restrict_off (ψ : AddChar F ℂ) (P D a b E Y : F[X]) (i j : ℕ) :
    off L ψ P D a b E Y i j =
      restrictedSum L ψ P D a b E Y i j - restrictedSum L ψ P D a b E Y 0 0 := by
  rw [off,window_diff,restrictedSum,restrictedSum,
    sum_sdiff_eq_sub (product_subset_product (zero_inc P D i) (zero_inc P D j))]

lemma total_eq (hp : P.Monic) (hψ : ψ ≠ 1) (D a b E Y : F[X]) :
    direct L P D a b E Y P.natDegree P.natDegree =
      restrictedSum L ψ P D a b E Y 0 0 := by
  have h := transform L hp hψ le_rfl le_rfl D a b E Y
  rw [Nat.sub_self] at h
  have hq : (Fintype.card F:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  exact mul_left_cancel₀ (pow_ne_zero _ hq) h

theorem off_eq (hp : P.Monic) (hψ : ψ ≠ 1) (hi : i ≤ P.natDegree) (hj : j ≤ P.natDegree)
    (D a b E Y : F[X]) :
    (Fintype.card F:ℂ)^(P.natDegree+P.natDegree) * direct L P D a b E Y i j -
      (Fintype.card F:ℂ)^(i+j)*direct L P D a b E Y P.natDegree P.natDegree =
        (Fintype.card F:ℂ)^(i+j) * off L ψ P D a b E Y (P.natDegree-i) (P.natDegree-j) := by
  rw [restrict_off,mul_sub,transform L hp hψ hi hj,total_eq L hp hψ]

def combined (ψ : AddChar F ℂ) (G D a b E Y : F[X]) (n i j : ℕ) :=
  ∑ J : M F n, off L ψ (G*J.val) D a b E Y i j

def collect (G D a b E Y : F[X]) (n i j : ℕ) :=
  ∑ J : M F n, direct L (G*J.val) D a b E Y i j

lemma collect_eq (hg : G.Monic) (hψ : ψ ≠ 1) (he : m = G.natDegree+n)
    (hi : i ≤ m) (hj : j ≤ m) (D a b E Y : F[X]) :
    (Fintype.card F:ℂ)^(m+m) * collect L G D a b E Y n i j -
      (Fintype.card F:ℂ)^(i+j)*collect L G D a b E Y n m m =
        (Fintype.card F:ℂ)^(i+j) * combined L ψ G D a b E Y n (m-i) (m-j) := by
  simp only [combined,collect,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun J _ => ?_
  have h : (G*J.val).natDegree = m := by rw [hg.natDegree_mul J.property.1,J.property.2,he]
  rw [← h]
  exact off_eq L (hg.mul J.property.1) hψ (hi.trans_eq h.symm) (hj.trans_eq h.symm) D a b E Y


variable {Q : Quad F}

def matchesBox (Q : Quad F) (D a b E Y : F[X]) :=
  ∀ x y, Q.eval x y = L.value a b (E+D*x) (Y+ -D*y)

omit [Fintype F] in
lemma shifted (hm : matchesBox L Q D a b E Y) (x y : F[X]) :
    matchesBox L (Q.shift x y) D a b (E+D*x) (Y+ -D*y) := by
  intro u v
  rw [Quad.shift_eval,hm]
  simp only [mul_add,add_assoc]

lemma matches_sum (hm : matchesBox L Q D a b E Y) (G : F[X]) (n i j : ℕ) :
    (Q.boxSum G n i j:ℂ) = collect L G D a b E Y n i j := by
  unfold matchesBox at hm
  rw [Q.box_swap]
  simp only [Quad.hit,hm,collect,direct,Form.hit,Complex.ofReal_sum,apply_ite Complex.ofReal,
    Complex.ofReal_one,Complex.ofReal_zero]

theorem fluct_eq (hm : matchesBox L Q D a b E Y) (hg : G.Monic) (hψ : ψ ≠ 1)
    (he : m = G.natDegree+n) (hi : i ≤ m) (hj : j ≤ m) :
    (Fintype.card F:ℂ)^(m+m)*(Q.fluct G n i j:ℂ) =
      (Fintype.card F:ℂ)^(i+j) * combined L ψ G D a b E Y n (m-i) (m-j) := by
  have hq : (Fintype.card F:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have h := Q.box_mean hg he.ge he.ge
  rw [Quad.fluct,← h,← collect_eq L hg hψ he hi hj]
  push_cast
  rw [matches_sum L hm,matches_sum L hm]
  field_simp

end Reciprocal
end DswBreach.Switch
end
end

/- Bend -/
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


namespace Reciprocal
variable (L : Form F[X]) {ψ : AddChar F ℂ} {α β : F[X]}

open FruitG1.Collapse OddTwin.Char3Prop26Final
variable {N : ℕ}

def aff (f : V F i → F[X]) := ∀ a b, f (a+b)+f 0 = f a + f b

def bend (ψ : AddChar F ℂ) (P α : F[X]) {f : V F i → F[X]} (hf : aff f) :
    Phase F i :=
  ψ.compAddMonoidHom
    { toFun := fun a => residueCoeff F P (-(α*(f a-f 0)))
      map_zero' := by simp [residueCoeff_zero]
      map_add' := fun a b => by
        change residueCoeff F P (-(α*(f (a+b)-f 0))) = _
        have h : f (a+b)-f 0 = (f a - f 0)+(f b - f 0) := by
          linear_combination hf a b
        rw [h,mul_add,neg_add,residueCoeff_add] }

variable {e e' : V F i → F[X]} {y₀ y₁ : V F j → F[X]}

omit [Fintype F] in
lemma bend_eq (ψ : AddChar F ℂ) (P α : F[X]) (he : aff e) (a : V F i) :
    residueChar F ψ P (-(α*e a)) =
      residueChar F ψ P (-(α*e 0)) * bend ψ P α he a := by
  change _ = _ * residueChar F ψ P (-(α*(e a-e 0)))
  rw [← residueChar_add]
  congr 1
  ring

def summand (ψ : AddChar F ℂ) (P α β c d : F[X]) (e : V F i → F[X]) (y₀ : V F j → F[X])
    (a : V F i) (b : V F j) :=
  box L ψ P (c+a.val) (d+b.val) (e a) (y₀ b) α β

lemma summand_eq (hp : P.Monic) (hψ : ψ ≠ 1) (he : aff e) (hy : aff y₀)
    (α β c d : F[X]) (a : V F i) (b : V F j) :
    summand L ψ P α β c d e y₀ a b =
      expo ψ P (e 0) (y₀ 0) α β *
        packet L ψ P α β c d (bend ψ P α he) (bend ψ P β hy) a b := by
  rw [packet_eq L hp hψ,summand,box,expo,expo,bend_eq ψ P α he a,bend_eq ψ P β hy b]
  ring

lemma pairing_const (f g : V F i → V F j → ℂ) (u v : ℂ) :
    pairing (fun x y => u*f x y) (fun x y => v*g x y) =
      u * conj v * pairing f g := by
  simp only [pairing,mul_sum,map_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma expo_norm (ψ : AddChar F ℂ) (P x y α β : F[X]) :
    ‖expo ψ P x y α β‖ = 1 := by
  rw [expo,norm_mul,Quad.char_norm,Quad.char_norm,mul_one]

theorem summand_pair (hk : lossAt F N K) (ha : A.Monic) (hb : B.Monic) (hr : R.Monic)
    (hc : IsCoprime A B) (hn : (A*R).natDegree ≤ N) (hm : (B*R).natDegree ≤ N)
    (hψ : ψ ≠ 1) (he : aff e) (hy : aff y₀) (he' : aff e') (hy' : aff y₁)
    (α β γ δ c d c' d' : F[X]) :
    ‖pairing (summand L ψ (A*R) α β c d e y₀) (summand L ψ (B*R) γ δ c' d' e' y₁)‖ ≤
      price L K ((A*B*R).natDegree-i) ((A*B*R).natDegree-j) A R α β γ δ B *
        (Fintype.card F:ℝ)^(i+j) := by
  rw [funext (fun x => funext (summand_eq L (ha.mul hr) hψ he hy α β c d x)),
    funext (fun x => funext (summand_eq L (hb.mul hr) hψ he' hy' γ δ c' d' x)),
    pairing_const,norm_mul,norm_mul,RCLike.norm_conj,expo_norm,expo_norm,one_mul,one_mul]
  exact packet_norm L hk ha hb hr hc hn hm hψ _ _ _ _ _ _ _ _ _ _ _ _

lemma pairing_sum {I₁ I₂ : Type} (H : Finset I₁) (W : Finset I₂)
    (f : I₁ → V F i → V F j → ℂ) (g : I₂ → V F i → V F j → ℂ) :
    ‖pairing (fun x y => ∑ a ∈ H, f a x y) (fun x y => ∑ b ∈ W, g b x y)‖ ≤
      ∑ a ∈ H, ∑ b ∈ W, ‖pairing (f a) (g b)‖ := by
  simp only [pairing,map_sum,sum_mul]
  simp only [mul_sum]
  rw [swap]
  exact (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)

end Reciprocal
end DswBreach.Switch
end
end

/- WindowPair -/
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


namespace Reciprocal
variable (L : Form F[X]) {ψ : AddChar F ℂ} {α β : F[X]}

open FruitG1.Collapse OddTwin.Char3Prop26Final
variable {N : ℕ}

variable {e e' : V F i → F[X]} {y₀ y₁ : V F j → F[X]} {u v : ℕ}

def width (r u v : ℕ) := max (u+max v r) (v+max u r)

def grain (A R : F[X]) :=
  (Fintype.card F:ℝ)^R.natDegree * scale R A 0 * scale R L.S 0

def volume (F : Type) [Field F] [Fintype F] (K i j k r u v : ℕ) :=
  (Fintype.card F:ℝ)^((k-i)+(k-j)) * (K:ℝ)^6 * (Fintype.card F:ℝ)^(i+j) *
    (2*(K:ℝ)*(Fintype.card F:ℝ)^width r u v)^2

lemma grain_nonneg (A R : F[X]) : 0 ≤ grain L A R := by unfold grain scale;positivity

lemma volume_nonneg (F : Type) [Field F] [Fintype F] (K i j k r u v : ℕ) :
    0 ≤ volume F K i j k r u v := by unfold volume;positivity

lemma volume_mono (i j K r u v : ℕ) (h : n ≤ k) :
    volume F K i j n r u v ≤ volume F K i j k r u v := by
  have hq : (1:ℝ) ≤ Fintype.card F := Nat.one_le_cast.mpr Fintype.card_pos
  unfold volume
  gcongr

lemma sum_prod_cap {I₁ I₂ : Type} (H : Finset I₁) (W : Finset I₂)
    (f : I₁ → ℝ) (g : I₂ → ℝ) {p t : ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ y, 0 ≤ g y) (ht : 0 ≤ t)
    (hp : ∑ x ∈ H, f x ≤ p) (hq : ∑ y ∈ W, g y ≤ p) :
    (∑ x ∈ H, ∑ y ∈ W, t * f x * g y) ≤ t * p^2 := by
  simp_rw [← mul_sum,← sum_mul,← mul_sum]
  rw [sq,← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hp ht) hq
    (sum_nonneg fun _ _ => hg _) (mul_nonneg ht ((sum_nonneg fun _ _ => hf _).trans hp))

def groupSum (ψ : AddChar F ℂ) (P D c d : F[X]) (e : V F i → F[X]) (y₀ : V F j → F[X])
    (u v : ℕ) (a : V F i) (b : V F j) :=
  off L ψ P D (c+a.val) (d+b.val) (e a) (y₀ b) u v

theorem window_pair (hk : lossAt F N K) (ha : A.Monic) (hb : B.Monic) (hr : R.Monic)
    (hc : IsCoprime A B) (hn : (A*R).natDegree ≤ N) (hm : (B*R).natDegree ≤ N)
    (hd : D.Monic) (hψ : ψ ≠ 1) (he : aff e) (hy : aff y₀) (he' : aff e') (hy' : aff y₁)
    (c d c' d' : F[X]) (u v : ℕ) :
    ‖pairing (groupSum L ψ (A*R) D c d e y₀ u v) (groupSum L ψ (B*R) D c' d' e' y₁ u v)‖ ≤
      volume F K i j (A*B*R).natDegree D.natDegree u v * grain L A R := by
  let q : ℝ := Fintype.card F
  let k := (A*B*R).natDegree
  let t := q^((k-i)+(k-j)) * (K:ℝ)^6 * q^(i+j) * grain L A R
  let f (x : Pair (A*R) (A*R)) := summand L ψ (A*R) x.1.val x.2.val c d e y₀
  let g (x : Pair (B*R) (B*R)) := summand L ψ (B*R) x.1.val x.2.val c' d' e' y₁
  apply le_trans (pairing_sum (window (A*R) D u v) (window (B*R) D u v) f g)
  let p (P : F[X]) (x : Pair P P) := scale P x.1.val x.2.val
  have hp (P : F[X]) (x : Pair P P) : 0 ≤ p P x := (scale_pos ..).le
  have ht : 0 ≤ t := by unfold t q;exact mul_nonneg (by positivity) (grain_nonneg ..)
  have h1 := sum_prod_cap _ _ (p (A*R)) (p (B*R)) (hp _) (hp _) ht
    (window_sum hk (ha.mul hr) hn hd u v) (window_sum hk (hb.mul hr) hm hd u v)
  apply le_trans _ (h1.trans _)
  · refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    apply le_trans (summand_pair L hk ha hb hr hc hn hm hψ he hy he' hy'
      x.1.val x.2.val y.1.val y.2.val c d c' d')
    unfold t p q k grain price
    rw [pow_add _ ((_ - _) + (_ - _))]
    exact le_of_eq (by ring)
  unfold t q k volume width
  exact le_of_eq (by ring)

end Reciprocal
end DswBreach.Switch
end
end

/- MonicPairs -/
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


namespace Reciprocal
variable (L : Form F[X]) {ψ : AddChar F ℂ} {α β : F[X]}

open FruitG1.Collapse OddTwin.Char3Prop26Final
variable {N : ℕ}

omit [Fintype F] in
lemma factors_coprime (hr : R.Monic) (ha : A.Monic) (h : R = common (R*A) (R*B) 0) :
    IsCoprime A B := by
  apply EuclideanDomain.isCoprime_of_dvd (fun he => ha.ne_zero he.1)
  intro z hz _ hx hy
  have hd : R*z ∣ R := by
    apply dvd_trans (dvd_common.mpr ⟨mul_dvd_mul_left R hx,mul_dvd_mul_left R hy,dvd_zero _⟩)
    rw [← h]
  have hv : z ∣ 1 := (mul_dvd_mul_iff_left hr.ne_zero).mp (by rw [mul_one];exact hd)
  exact hz (isUnit_of_dvd_one hv)

omit [Fintype F] in
lemma monic_split (J H : M F n) :
    ∃ d ∈ range (n+1), ∃ T : M F d, ∃ A B : M F (n-d),
      J.val=T.val*A.val ∧ H.val=T.val*B.val ∧ IsCoprime A.val B.val := by
  let R := common J.val H.val 0
  have hr : R.Monic := common_monic J.property.1 _ _
  obtain ⟨hj,hb,_⟩ := dvd_common.mp (dvd_refl (common J.val H.val 0))
  obtain ⟨ha,he,_⟩ := div_monic_of_mem_monicDivisors J.property.1
    ((mem_monicDivisors_iff J.property.1.ne_zero).mpr ⟨hr,hj⟩)
  obtain ⟨hc,hf,_⟩ := div_monic_of_mem_monicDivisors H.property.1
    ((mem_monicDivisors_iff H.property.1.ne_zero).mpr ⟨hr,hb⟩)
  have h1 : R.natDegree+(J.val/R).natDegree = n := by rw [← hr.natDegree_mul ha,he,J.property.2]
  have h2 : R.natDegree+(H.val/R).natDegree = n := by rw [← hr.natDegree_mul hc,hf,H.property.2]
  refine ⟨R.natDegree,mem_range.mpr (by omega),⟨R,hr,rfl⟩,
    ⟨J.val/R,ha,by omega⟩,⟨H.val/R,hc,by omega⟩,he.symm,hf.symm,?_⟩
  exact factors_coprime hr ha (B := H.val/R) (by rw [he,hf])

omit [Fintype F] in
lemma common_swap (ha : A.Monic) (hb : B.Monic) :
    (common A B 0).natDegree = (common B A 0).natDegree := by
  have h (X Y : F[X]) : common X Y 0 ∣ common Y X 0 := by
    obtain ⟨hx,hy,_⟩ := dvd_common.mp (dvd_refl (common X Y 0))
    exact dvd_common.mpr ⟨hy,hx,dvd_zero _⟩
  exact le_antisymm (natDegree_le_of_dvd (h A B) (common_monic hb A 0).ne_zero)
    (natDegree_le_of_dvd (h B A) (common_monic ha B 0).ne_zero)

lemma scale_average (hk : lossAt F N K) (hs : S ≠ 0) (hn : S.natDegree ≤ N) (n : ℕ) :
    (∑ J : M F n, scale J.val S 0) ≤ (K:ℝ)*(Fintype.card F:ℝ)^n := by
  let U := univ.image (fun J : M F n => J.val)
  have hU (P) (h : P ∈ U) : P ∈ M F n := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    exact x.property
  have h := common_average hU hs 0
  unfold U at h
  rw [sum_image Subtype.val_injective.injOn] at h
  have h1 := hk (normalize S) (monic_normalize hs).ne_zero (by rwa [natDegree_normalize])
  unfold scale
  exact_mod_cast h.trans (Nat.mul_le_mul_right _ h1)

lemma scaled_average (hk : lossAt F N K) (hg : G.Monic) (hs : S ≠ 0) (hn : S.natDegree ≤ N)
    (n : ℕ) :
    (∑ J : M F n, scale (G*J.val) S 0) ≤
      (Fintype.card F:ℝ)^G.natDegree * ((K:ℝ)*(Fintype.card F:ℝ)^n) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (scale_average hk hs hn n) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun J _ => ?_
  obtain ⟨h1,h2,_⟩ := dvd_common.mp (dvd_refl (common (G*J.val) S 0))
  obtain ⟨A,B,ha,hb,he⟩ := exists_dvd_and_dvd_of_dvd_mul h1
  rw [he] at h2
  have h3 : common (G*J.val) S 0 ∣ G * common J.val S 0 := by
    rw [he]
    exact mul_dvd_mul ha (dvd_common.mpr ⟨hb,(dvd_mul_left B A).trans h2,dvd_zero _⟩)
  have hm := common_monic J.property.1 S 0
  have h := natDegree_le_of_dvd h3 (hg.mul hm).ne_zero
  rw [hg.natDegree_mul hm] at h
  rw [scale,scale,← pow_add]
  exact pow_le_pow_right₀ (Nat.one_le_cast.mpr Fintype.card_pos) h


lemma grain_left (hk : lossAt F N K) (hr : R.Monic) (hn : R.natDegree ≤ N) (m : ℕ) :
    (∑ A : M F m, ∑ _ : M F m, grain L A.val R) ≤
      (Fintype.card F:ℝ)^m * ((Fintype.card F:ℝ)^R.natDegree *
        ((K:ℝ)*(Fintype.card F:ℝ)^m) * scale R L.S 0) := by
  have hs := scale_average hk hr.ne_zero hn m
  have he (A : M F m) : grain L A.val R =
      (Fintype.card F:ℝ)^R.natDegree * scale A.val R 0 * scale R L.S 0 := by
    unfold grain scale
    rw [common_swap hr A.property.1]
  simp only [sum_const,card_univ,card_M,nsmul_eq_mul,Nat.cast_pow,he,← mul_sum,← sum_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hs (by positivity)) (scale_pos ..).le) (by positivity)

lemma grain_sum (hk : lossAt F N K) (hg : G.Monic) (hs : L.S ≠ 0) (ht : L.S.natDegree ≤ N)
    (hn : G.natDegree+n ≤ N) (hd : d ≤ n) :
    (∑ T : M F d, ∑ A : M F (n-d), ∑ _ : M F (n-d), grain L A.val (G*T.val)) ≤
      (K:ℝ)^2 * (Fintype.card F:ℝ)^(G.natDegree+n+(G.natDegree+n)) := by
  let q : ℝ := Fintype.card F
  have h1 (T : M F d) : (G*T.val).natDegree = G.natDegree+d := by
    rw [hg.natDegree_mul T.property.1,T.property.2]
  apply le_trans (sum_le_sum fun T _ => grain_left L hk (hg.mul T.property.1)
    ((h1 T).le.trans (by omega)) (n-d))
  simp only [h1,← mul_sum]
  have he := scaled_average hk hg hs ht d
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left he (by positivity)) (by positivity))
  rw [show G.natDegree+n+(G.natDegree+n) =
    (n-d)+(G.natDegree+d)+(n-d)+G.natDegree+d by omega]
  simp only [pow_add]
  exact le_of_eq (by ring)

variable {Q : F[X]}
def ticket (J H T A B : F[X]) (c : ℝ) :=
  if J=T*A ∧ H=T*B then c else 0

lemma ticket_sum (T : M F d) (A B : M F (n-d)) {c : ℝ} (hc : 0 ≤ c) :
    (∑ J : M F n, ∑ H : M F n, ticket J.val H.val T.val A.val B.val c) ≤ c := by
  have he : (∑ J : M F n, if J.val=T.val*A.val then c else 0) ≤ c := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have h1 : ((univ : Finset (M F n)).filter fun J => J.val=T.val*A.val).card ≤ 1 :=
      card_le_one.mpr (fun _ hx _ hy => Subtype.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm))
    exact mul_le_of_le_one_left hc (by exact_mod_cast h1)
  rw [sum_comm]
  have hh (H : M F n) : (∑ J : M F n, ticket J.val H.val T.val A.val B.val c) ≤
      if H.val=T.val*B.val then c else 0 := by
    by_cases h : H.val=T.val*B.val
    · simpa only [ticket,h,and_true,↓reduceIte] using he
    simp [ticket,h]
  apply le_trans (sum_le_sum fun H _ => hh H)
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have h1 : ((univ : Finset (M F n)).filter fun H => H.val=T.val*B.val).card ≤ 1 :=
    card_le_one.mpr (fun _ hx _ hy => Subtype.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm))
  exact mul_le_of_le_one_left hc (by exact_mod_cast h1)


lemma pair_outer {I : Type} (H : Finset I) (f : M F n → M F n → I → ℝ) :
    (∑ x, ∑ y, ∑ z ∈ H, f x y z) = ∑ z ∈ H, ∑ x, ∑ y, f x y z := by
  simp_rw [sum_comm (s := univ) (t := H)]

lemma cover_sum (f : M F n → M F n → ℝ)
    (w : ∀ d, M F d → M F (n-d) → M F (n-d) → ℝ)
    (h0 : ∀ d T A B, 0 ≤ w d T A B)
    (hf : ∀ J H : M F n, ∀ d ∈ range (n+1), ∀ T : M F d, ∀ A B : M F (n-d),
      J.val=T.val*A.val → H.val=T.val*B.val → IsCoprime A.val B.val → f J H ≤ w d T A B) :
    (∑ J, ∑ H, f J H) ≤
      ∑ d ∈ range (n+1), ∑ T, ∑ A, ∑ B, w d T A B := by
  let c (J H : M F n) (d : ℕ) (T : M F d) (A B : M F (n-d)) :=
    ticket J.val H.val T.val A.val B.val (w d T A B)
  have h1 (J H d T A B) : 0 ≤ c J H d T A B := by
    unfold c ticket
    split
    · exact h0 ..
    exact le_rfl
  have hh (J H : M F n) : f J H ≤
      ∑ d ∈ range (n+1), ∑ T, ∑ A, ∑ B, c J H d T A B := by
    obtain ⟨d,hd,T,A,B,hJ,hH,hc⟩ := monic_split J H
    apply le_trans _ (single_le_sum (f := fun d => ∑ T, ∑ A, ∑ B, c J H d T A B)
      (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
        sum_nonneg fun _ _ => h1 ..) hd)
    apply le_trans _ (single_le_sum (f := fun T => ∑ A, ∑ B, c J H d T A B)
      (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => h1 ..) (mem_univ T))
    apply le_trans _ (single_le_sum (f := fun A => ∑ B, c J H d T A B)
      (fun _ _ => sum_nonneg fun _ _ => h1 ..) (mem_univ A))
    apply le_trans _ (single_le_sum (f := c J H d T A) (fun _ _ => h1 ..) (mem_univ B))
    rw [show c J H d T A B = w d T A B from ite_eq_left ⟨hJ,hH⟩]
    exact hf J H d hd T A B hJ hH hc
  apply le_trans (sum_le_sum fun J _ => sum_le_sum fun H _ => hh J H)
  simp_rw [pair_outer (F := F) (n := n)]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
    sum_le_sum fun _ _ => ticket_sum _ _ _ (h0 ..)

end Reciprocal
end DswBreach.Switch
end
end

/- Correlation -/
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


namespace Reciprocal
variable (L : Form F[X]) {ψ : AddChar F ℂ} {α β : F[X]}

open FruitG1.Collapse OddTwin.Char3Prop26Final
variable {N : ℕ}

variable {e e' : V F i → F[X]} {y₀ y₁ : V F j → F[X]}

def family (ψ : AddChar F ℂ) (G D c d : F[X]) (e : V F i → F[X]) (y₀ : V F j → F[X])
    (n u v : ℕ) (a : V F i) (b : V F j) :=
  combined L ψ G D (c+a.val) (d+b.val) (e a) (y₀ b) n u v

def budget (F : Type) [Field F] [Fintype F] (K i j g r n u v : ℕ) :=
  ((n:ℝ)+1) * (volume F K i j (g+n+n) r u v *
    ((K:ℝ)^2 * (Fintype.card F:ℝ)^(g+n+(g+n))))

lemma moduli_sum (hk : lossAt F N K) (hg : G.Monic) (hs : L.S ≠ 0) (ht : L.S.natDegree ≤ N)
    (hn : G.natDegree+n ≤ N) (f : M F n → M F n → ℝ)
    {p : ℝ} (hp : 0 ≤ p)
    (hf : ∀ J H : M F n, ∀ d ∈ range (n+1), ∀ T : M F d, ∀ A B : M F (n-d),
      J.val=T.val*A.val → H.val=T.val*B.val → IsCoprime A.val B.val →
        f J H ≤ p * grain L A.val (G*T.val)) :
    (∑ J, ∑ H, f J H) ≤
      ((n:ℝ)+1) * (p * ((K:ℝ)^2 * (Fintype.card F:ℝ)^(G.natDegree+n+(G.natDegree+n)))) := by
  apply le_trans (cover_sum f (fun _ T A _ => p*grain L A.val (G*T.val))
    (fun _ _ _ _ => mul_nonneg hp (grain_nonneg ..)) hf)
  conv_rhs => rw [← Nat.cast_succ,← nsmul_eq_mul,← card_range n.succ]
  refine sum_le_card_nsmul _ _ _ fun d hd => ?_
  simp only [← mul_sum]
  exact mul_le_mul_of_nonneg_left (grain_sum L hk hg hs ht hn
    (Nat.le_of_lt_succ (mem_range.mp hd))) hp

theorem correlation (hk : lossAt F N K) (hg : G.Monic) (hs : L.S ≠ 0) (ht : L.S.natDegree ≤ N)
    (hn : G.natDegree+n ≤ N) (hd : D.Monic) (hψ : ψ ≠ 1)
    (he : aff e) (hy : aff y₀) (he' : aff e') (hy' : aff y₁)
    (c d c' d' : F[X]) (u v : ℕ) :
    ‖pairing (family L ψ G D c d e y₀ n u v) (family L ψ G D c' d' e' y₁ n u v)‖ ≤
      budget F K i j G.natDegree D.natDegree n u v := by
  let f (J : M F n) := groupSum L ψ (G*J.val) D c d e y₀ u v
  let f' (J : M F n) := groupSum L ψ (G*J.val) D c' d' e' y₁ u v
  apply le_trans (pairing_sum univ univ f f')
  apply moduli_sum L hk hg hs ht hn _ (volume_nonneg ..)
  intro J H d₀ hd₀ T A B hJ hH hab
  have hA : G*J.val = A.val*(G*T.val) := by rw [hJ];ring
  have hB : G*H.val = B.val*(G*T.val) := by rw [hH];ring
  have hn1 : (A.val*(G*T.val)).natDegree ≤ N := by
    rw [← hA,hg.natDegree_mul J.property.1,J.property.2];exact hn
  have hn2 : (B.val*(G*T.val)).natDegree ≤ N := by
    rw [← hB,hg.natDegree_mul H.property.1,H.property.2];exact hn
  have hh : (A.val*B.val*(G*T.val)).natDegree ≤ G.natDegree+n+n := by
    rw [(A.property.1.mul B.property.1).natDegree_mul (hg.mul T.property.1),
      A.property.1.natDegree_mul B.property.1,hg.natDegree_mul T.property.1,A.property.2,
      B.property.2,T.property.2]
    have := mem_range.mp hd₀
    omega
  unfold f f'
  rw [hA,hB]
  exact (window_pair L hk A.property.1 B.property.1 (hg.mul T.property.1) hab hn1 hn2
    hd hψ he hy he' hy' c d c' d' u v).trans
      (mul_le_mul_of_nonneg_right (volume_mono _ _ _ _ _ _ hh) (grain_nonneg ..))


lemma pairing_self (f : V F i → V F j → ℂ) :
    ‖pairing f f‖ = ∑ a, ∑ b, ‖f a b‖^2 := by
  have h : pairing f f = ((∑ a, ∑ b, ‖f a b‖^2 : ℝ):ℂ) := by
    simp only [pairing,Complex.ofReal_sum,Complex.ofReal_pow,Complex.mul_conj']
  rw [h,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]

variable {u v : ℕ}
def debit (K q : ℝ) (i j g r n u v : ℕ) :=
  4*((n:ℝ)+1)*K^10*q^((g+n+n-i)+(g+n+n-j)+i+j+2*width r u v)

lemma budget_eq (F : Type) [Field F] [Fintype F] (K i j g r n u v : ℕ) :
    budget F K i j g r n u v =
      debit K (Fintype.card F) i j g r n u v * (Fintype.card F:ℝ)^(2*(g+n)) := by
  unfold budget volume debit
  simp only [two_mul,pow_add]
  ring

lemma family_square (hk : lossAt F N K) (hg : G.Monic) (hs : L.S ≠ 0) (ht : L.S.natDegree ≤ N)
    (hn : G.natDegree+n ≤ N) (hd : D.Monic) (hψ : ψ ≠ 1)
    (he : aff e) (hy : aff y₀) (c d : F[X]) (u v : ℕ) :
    (∑ a, ∑ b, ‖family L ψ G D c d e y₀ n u v a b‖^2) ≤
      debit K (Fintype.card F) i j G.natDegree D.natDegree n u v *
        (Fintype.card F:ℝ)^(2*(G.natDegree+n)) := by
  rw [← pairing_self,← budget_eq]
  exact correlation L hk hg hs ht hn hd hψ he hy he hy c d c d u v

end Reciprocal
end DswBreach.Switch
end
end

/- MeanFluct -/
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


namespace Reciprocal
variable (L : Form F[X]) {ψ : AddChar F ℂ} {α β : F[X]}

open FruitG1.Collapse OddTwin.Char3Prop26Final
variable {N : ℕ}

variable {e : V F i → F[X]} {y₀ : V F j → F[X]}
variable {u v : ℕ} {c : F[X]}

structure Chart (Q : V F i → V F j → Quad F) (D : F[X]) where
  c : F[X]
  d : F[X]
  e : V F i → F[X]
  y₀ : V F j → F[X]
  he : aff e
  hy : aff y₀
  param : ∀ a b, matchesBox L (Q a b) D (c+a.val) (d+b.val) (e a) (y₀ b)

variable {Q : V F i → V F j → Quad F}

def move (h : Chart L Q D) (x y : F[X]) :
    Chart L (fun a b => (Q a b).shift x y) D where
  c := h.c
  d := h.d
  e a := h.e a + D*x
  y₀ b := h.y₀ b + -D*y
  he := fun a b => by dsimp;linear_combination h.he a b
  hy := fun a b => by dsimp;linear_combination h.hy a b
  param a b := shifted L (h.param a b) x y

lemma norm_eq (h : Chart L Q D) (hg : G.Monic) (hψ : ψ ≠ 1)
    (hu : u ≤ G.natDegree+n) (hv : v ≤ G.natDegree+n) (a : V F i) (b : V F j) :
    (Fintype.card F:ℝ)^(2*(G.natDegree+n))*|(Q a b).fluct G n u v| =
    (Fintype.card F:ℝ)^(u+v)*‖family L ψ G D h.c h.d h.e h.y₀ n
      (G.natDegree+n-u) (G.natDegree+n-v) a b‖ := by
  have hz := congrArg norm (fluct_eq L (h.param a b) hg hψ rfl hu hv)
  simpa only [norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,two_mul,family]
    using hz

lemma square_eq (h : Chart L Q D) (hg : G.Monic) (hψ : ψ ≠ 1)
    (hu : u ≤ G.natDegree+n) (hv : v ≤ G.natDegree+n) (a : V F i) (b : V F j) :
    ((Fintype.card F:ℝ)^(2*(G.natDegree+n)))^2*((Q a b).fluct G n u v)^2 =
    ((Fintype.card F:ℝ)^(u+v))^2 * ‖family L ψ G D h.c h.d h.e h.y₀ n
      (G.natDegree+n-u) (G.natDegree+n-v) a b‖^2 := by
  rw [← sq_abs ((Q a b).fluct G n u v),← mul_pow,← mul_pow, norm_eq L h hg hψ hu hv a b]

theorem fluct_energy (hk : lossAt F N K) (hg : G.Monic) (hs : L.S ≠ 0) (ht : L.S.natDegree ≤ N)
    (hn : G.natDegree+n ≤ N) (hd : D.Monic) (hψ : ψ ≠ 1)
    (hu : u ≤ G.natDegree+n) (hv : v ≤ G.natDegree+n) (h : Chart L Q D) :
    (Fintype.card F:ℝ)^(2*(G.natDegree+n)) *
        (∑ a, ∑ b, ((Q a b).fluct G n u v)^2) ≤
      ((Fintype.card F:ℝ)^(u+v))^2 * debit K (Fintype.card F) i j G.natDegree D.natDegree n
        (G.natDegree+n-u) (G.natDegree+n-v) := by
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < (Fintype.card F:ℝ)^(2*(G.natDegree+n)))
  rw [← mul_assoc,← sq]
  conv_lhs => simp only [mul_sum,square_eq L h hg hψ hu hv]
  simp only [← mul_sum]
  rw [mul_comm _ (_^2 * debit ..),mul_assoc (_^2 : ℝ) (debit ..)]
  exact mul_le_mul_of_nonneg_left (family_square L hk hg hs ht hn hd hψ h.he h.hy _ _ _ _)
    (by positivity)

end Reciprocal
end DswBreach.Switch
end
end

/- MeanBand -/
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


namespace Reciprocal
variable (L : Form F[X]) {ψ : AddChar F ℂ} {α β : F[X]}

open FruitG1.Collapse OddTwin.Char3Prop26Final
variable {N : ℕ}

variable {Q : V F i → V F j → Quad F} {u v t : ℕ}

lemma osc_square (Q : Quad F) (hg : G.Monic) (hu : u ≤ l) (hv : v ≤ m)
    (hs : Q.Stable l m u v (d+t)) {T : Finset (Quad.Point F l m)}
    (hT : Q.band l m (d+t) ⊆ T) {B : ℝ} (hB : ((Q.band l m (d+t)).card:ℝ) ≤ B) :
    ((Fintype.card F:ℝ)^(u+v))^2 * (Q.osc G l m d t)^2 ≤
      B * ∑ e ∈ T, ((Q.shift e.1.val e.2.val).fluct G t u v)^2 := by
  let W := Q.band l m (d+t)
  let f := fun e : Quad.Point F l m => (Q.shift e.1.val e.2.val).fluct G t u v
  rw [← mul_pow,Q.osc_change hg hu hv hs]
  have hh : (∑ e ∈ W, f e)^2 ≤ (W.card:ℝ)*∑ e ∈ W, (f e)^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq W (fun _ => (1:ℝ)) f
  apply le_trans hh
  exact mul_le_mul hB (sum_le_sum_of_subset_of_nonneg hT (fun _ _ _ => sq_nonneg _))
    (sum_nonneg fun _ _ => sq_nonneg _) ((Nat.cast_nonneg _).trans hB)

lemma sum_point {I : Type} (H : Finset I) (f : V F i → V F j → I → ℝ) :
    (∑ x, ∑ y, ∑ z ∈ H, f x y z) = ∑ z ∈ H, ∑ x, ∑ y, f x y z := by
  simp_rw [sum_comm (s := univ) (t := H)]

theorem osc_energy (hk : lossAt F N K) (hg : G.Monic) (hs : L.S ≠ 0) (ht : L.S.natDegree ≤ N)
    (hn : G.natDegree+t ≤ N) (hd : D.Monic) (hψ : ψ ≠ 1) (h : Chart L Q D)
    (hu : u ≤ l) (hv : v ≤ m) (hi : u ≤ G.natDegree+t) (hj : v ≤ G.natDegree+t)
    (hst : ∀ a b, (Q a b).Stable l m u v (d+t))
    {T : Finset (Quad.Point F l m)} (hT : ∀ a b, (Q a b).band l m (d+t) ⊆ T)
    {B : ℝ} (hB : ∀ a b, (((Q a b).band l m (d+t)).card:ℝ) ≤ B) :
    (Fintype.card F:ℝ)^(2*(G.natDegree+t)) *
        (∑ a, ∑ b, ((Q a b).osc G l m d t)^2) ≤
      B * (T.card:ℝ) * debit K (Fintype.card F) i j G.natDegree D.natDegree t
        (G.natDegree+t-u) (G.natDegree+t-v) := by
  let q : ℝ := Fintype.card F
  let w := debit K (Fintype.card F) i j G.natDegree D.natDegree t
        (G.natDegree+t-u) (G.natDegree+t-v)
  let f (a : V F i) (b : V F j) (e : Quad.Point F l m) :=
    (((Q a b).shift e.1.val e.2.val).fluct G t u v)^2
  have he (e : Quad.Point F l m) :
      q^(2*(G.natDegree+t)) * (∑ a, ∑ b, f a b e) ≤ (q^(u+v))^2 * w :=
    fluct_energy L hk hg hs ht hn hd hψ hi hj (move L h _ _)
  have hp : 0 ≤ B := (Nat.cast_nonneg _).trans (hB 0 0)
  have h1 : (q^(u+v))^2*(∑ a, ∑ b, ((Q a b).osc G l m d t)^2) ≤
      B * ∑ e ∈ T, ∑ a, ∑ b, f a b e := by
    rw [← sum_point T f]
    simp only [mul_sum]
    exact sum_le_sum fun a _ => sum_le_sum fun b _ =>
      (osc_square (Q a b) hg hu hv (hst a b) (hT a b) (hB a b)).trans_eq (mul_sum ..)
  apply le_of_mul_le_mul_left _ (by unfold q;positivity : (0:ℝ) < (q^(u+v))^2)
  rw [mul_left_comm]
  apply le_trans (mul_le_mul_of_nonneg_left h1 (by positivity))
  rw [mul_left_comm _ B,mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left (sum_le_card_nsmul _ _ _ (fun e _ => he e)) hp)
  rw [nsmul_eq_mul]
  change B * ((T.card:ℝ)*((q^(u+v))^2*w)) ≤ (q^(u+v))^2*(B*T.card*w)
  exact le_of_eq (by ring)

end Reciprocal
end DswBreach.Switch
end
end
