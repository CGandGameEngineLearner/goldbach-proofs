import Conjectures.Goldbach.DswBreachCut.SmallTotal

/- LargeTest -/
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


omit [Fintype F] in
lemma monic_word (hd : D.Monic) (he : d = δ+D.natDegree+k)
    (a μ : F[X]) (s : Fin k → F) (x : V F δ) :
    X^k*(center D a μ s d + D*x.val)+a*PP k 1 s ∈ M F d := by
  apply (mem_M_iff_sub_X_pow_mem_V F).mpr
  have hm := LT_mono (by omega : k+D.natDegree ≤ d) (low_mod hd d a μ s)
  have hp := (monic_X_pow k (R := F)).mul hd
  have h1 := (mul_lt_iff hp.ne_zero _ _).mpr x.property
  rw [(monic_X_pow k).natDegree_mul hd,natDegree_X_pow,show δ+(k+D.natDegree)=d by omega] at h1
  convert (V F d).add_mem hm h1 using 1
  ring

omit [Fintype F] in
lemma value_degree (hd : D.Monic) (he : d = δ+D.natDegree+k)
    (hs : shapeAt L s t) (ha : a ∈ V F (d+1)) (hb : b ∈ V F (d+1))
    (μ ν : F[X]) (x y : V F δ) :
    (L.value a b (center D a μ s d + D*x.val) (-(center D b ν t d + D*y.val))).natDegree ≤
      k+d+d := by
  have h1 := low_monic (monic_word hd he a μ s x)
  have h2 := low_monic (monic_word hd he b ν t y)
  have hh := upper hs.2 ha hb h1 h2
  have ht := adjust_val L s t a b (center D a μ s d + D*x.val) (-(center D b ν t d + D*y.val))
  rw [mul_neg,neg_neg] at ht
  rw [ht] at hh
  have hm := (monic_X_pow k (R := F)).mul (monic_X_pow k)
  rw [show k+d+(d+1) = k+d+d+1 by omega] at hh
  generalize L.value a b _ _ = Z at hh ⊢
  by_cases h : Z = 0
  · simp [h]
  have hn := (mem_lt_iff (mul_ne_zero hm.ne_zero h)).mp hh
  rw [natDegree_mul hm.ne_zero h] at hn
  omega

lemma flip_bound (hk : lossAt F N K) (hi : I.Monic) (hn : Z.natDegree ≤ N)
    (f : F[X]) (z : ℕ) :
    |flipped z f I Z| ≤ K := by
  rw [← flip_all hi]
  split
  · simp
  rename_i hz
  rw [Nat.abs_cast]
  apply Nat.cast_le.mpr
  apply le_trans _ (hk Z hz hn)
  refine card_le_card fun P hP => ?_
  obtain ⟨hm,_,h⟩ := mem_filter.mp hP
  exact (mem_monicDivisors_iff hz).mpr ⟨(mem_monics.mp hm).1,(dvd_mul_right P I).trans h⟩

def candidates (P D A E : F[X]) (δ : ℕ) :=
  (univ : Finset (V F δ)).filter fun x => P ∣ A+D*x.val-E

lemma count_candidates (hp : P.Monic) (hc : IsCoprime D P) (A E : F[X]) (δ : ℕ) :
    (candidates P D A E δ).card ≤ Fintype.card F^(δ-P.natDegree) := by
  obtain ⟨R,hR⟩ := move_class hc (A-E)
  have he (x : V F δ) : (P ∣ A+D*x.val-E) = (P ∣ x.val-R) := by
    rw [add_sub_right_comm,hR]
  simp only [candidates,he]
  rcases le_total P.natDegree δ with h|h
  · exact (residue_exact hp h R).le
  rw [Nat.sub_eq_zero_of_le h,pow_zero]
  exact residue_one hp h R

end Shell
end Central
end DswBreach.Switch
end
end

/- LargeCosts -/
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


def present (I D A : F[X]) (δ : ℕ) :=
  ∃ x : V F δ, I ∣ A+D*x.val

lemma absent (hn : ¬ present w.2.1 D A δ) (L : Form F[X]) (G R a b : F[X])
    (z H : ℕ) :
    partSum D z δ H flipped L a b A R w G = 0 := by
  have hx (x y : V F δ) : ¬ accepts L a b (A+D*x.val) (-(R+D*y.val)) w :=
    fun h => hn ⟨x,h.2.2.2.2.2.1⟩
  simp only [partSum,localTest,ite_eq_right (hx _ _),zero_mul,sum_const_zero]

lemma fiber_bound {X Y : Type} [Fintype X] [Fintype Y] (P : X → Prop) (Q : Y → Prop)
    (f : X → Y → ℝ) (hf : ∀ x y, ¬ (P x ∧ Q y) → f x y = 0)
    {B : ℝ} (hb : 0 ≤ B) (h : ∀ x y, |f x y| ≤ B) {i j : ℕ}
    (hx : (univ.filter P).card ≤ i) (hy : (univ.filter Q).card ≤ j) :
    |∑ x, ∑ y, f x y| ≤ (i:ℝ)*(j*B) := by
  have h1 (x) (hx' : ¬ P x) : (∑ y, f x y) = 0 :=
    sum_eq_zero fun y _ => hf x y (fun he => hx' he.1)
  rw [← sum_subset (subset_univ (univ.filter P)) (fun x _ hh => h1 x
    (fun h0 => hh (mem_filter.mpr ⟨mem_univ _,h0⟩)))]
  apply le_trans (abs_sum_le_sum_abs ..)
  apply le_trans (sum_le_card_nsmul _ _ ((j:ℝ)*B) ?_)
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hx) (by positivity)
  intro x _
  rw [← sum_subset (subset_univ (univ.filter Q)) (fun y _ hh => hf x y
    (fun h0 => hh (mem_filter.mpr ⟨mem_univ _,h0.2⟩)))]
  apply le_trans (abs_sum_le_sum_abs ..)
  apply le_trans (sum_le_card_nsmul _ _ B (fun y _ => h x y))
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hy) hb

lemma short_general (h : Split L a b w) (hc : IsCoprime (factor w) D)
    (hk : lossAt F N K) (hn : ∀ x y : V F δ,
      (L.value a b (A+D*x.val) (-(R+D*y.val))).natDegree ≤ N) (z H : ℕ) (G : F[X]) :
    |partSum D z δ H flipped L a b A R w G| ≤
      (K:ℝ)*(Fintype.card F:ℝ)^((δ-h.left.natDegree)+(δ-h.right.natDegree)+H+H) := by
  have h1 := count_candidates h.left_monic
    (hc.symm.of_isCoprime_of_dvd_right h.left_dvd) A h.point δ
  have h2 := count_candidates h.right_monic
    (hc.symm.of_isCoprime_of_dvd_right h.right_dvd).neg_left (-R) h.other δ
  let f (x y : V F δ) := localTest flipped L z a b (A+D*x.val) (-(R+D*y.val)) w G *
    (Fintype.card F:ℝ)^(H+H)
  have hf (x y : V F δ) (he : ¬ (h.left ∣ A+D*x.val-h.point ∧
      h.right ∣ -R+ -D*y.val-h.other)) : f x y = 0 := by
    simp only [f,localTest,h.admits_iff,neg_add]
    rw [neg_mul] at he
    rw [ite_eq_right he,zero_mul]
  have h3 (x y) : |f x y| ≤ (K:ℝ)*(Fintype.card F:ℝ)^(H+H) := by
    unfold f
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (Fintype.card F:ℝ)^(H+H))]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold localTest
    split
    · exact flip_bound hk h.im (hn x y) _ _
    simp
  apply le_trans (fiber_bound _ _ f hf (by positivity) h3 h1 h2)
  simp only [Nat.cast_pow,pow_add]
  exact le_of_eq (by ring)

lemma full_general (h : Split L a b w) (hc : IsCoprime (factor w) D)
    (hs : L.S ≠ 0) (hd : D.Monic) (hg : G.Monic) (hk : lossAt F N K)
    (hn : 2*D.natDegree+L.S.natDegree ≤ N) (hz : z ≤ N)
    (hl : (G*factor w).natDegree ≤ z) (A R : F[X]) :
    |partSum D z z 0 (long F) L a b A R w G| ≤ (K:ℝ)^3*
      (Fintype.card F:ℝ)^((z-h.left.natDegree)+(z-h.right.natDegree)) := by
  obtain ⟨p⟩ := parameters h hc A R
  obtain ⟨l,he⟩ := Nat.exists_eq_add_of_le hl
  have hq : p.quad.S.natDegree ≤ N := by
    change (-D^2*h.adj.N.S).natDegree ≤ N
    apply natDegree_mul_le.trans
    rw [natDegree_neg,natDegree_pow]
    have h1 := natDegree_le_of_dvd (show h.adj.N.S ∣ L.S from ⟨h.U,h.adj.base.trans (mul_comm ..)⟩) hs
    omega
  have hl' : G.natDegree+l ≤ N := by
    rw [hg.natDegree_mul h.factor_monic] at he
    omega
  rw [p.full hs hg he,abs_mul,abs_pow,Nat.abs_cast,mul_comm]
  exact mul_le_mul_of_nonneg_right (uniform_bias p.quad hk hg (p.s_ne hd hs) hq hl') (by positivity)

end Shell
end Central
end DswBreach.Switch
end
end

/- BigSplit -/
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


def ambient (q K : ℝ) (H δ : ℕ) := (K+K^3)*q^(2*H+δ)
def peak (D I a b A : F[X]) (K H δ : ℕ) :=
  if I ∣ a ∧ I ∣ b ∧ present I D A δ then
    (K:ℝ)*(Fintype.card F:ℝ)^(2*H+I.natDegree) else 0

lemma peak_nonneg (D I a b A : F[X]) (K H δ : ℕ) : 0 ≤ peak D I a b A K H δ := by
  unfold peak
  split <;> positivity

omit [Fintype F] in
lemma min_degrees (h : Split L a b w) :
    w.2.1.natDegree ≤ h.left.natDegree ∧ w.2.1.natDegree ≤ h.right.natDegree := by
  rw [Split.left,Split.right,h.im.natDegree_mul h.bm,h.im.natDegree_mul h.cm]
  omega

omit [Fintype F] in
lemma content (h : Split L a b w) : w.2.1 ∣ a ∧ w.2.1 ∣ b := by
  constructor
  · rw [h.au,mul_assoc,mul_assoc]
    exact dvd_mul_right ..
  rw [h.bv,mul_assoc,mul_assoc]
  exact dvd_mul_right ..

lemma big_short (h : Split L a b w) (hc : IsCoprime (factor w) D)
    (hk : lossAt F N K) (hn : ∀ x y : V F δ,
      (L.value a b (A+D*x.val) (-(R+D*y.val))).natDegree ≤ N)
    (hb : ¬ small h δ) (G : F[X]) (H : ℕ) :
    (Fintype.card F:ℝ)^w.2.1.natDegree *
        |partSum D (H+δ) δ H flipped L a b A R w G| ≤
      K*(Fintype.card F:ℝ)^(2*H+δ) + peak D w.2.1 a b A K H δ := by
  have hq : 1 ≤ (Fintype.card F:ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have h1 := min_degrees h
  have ha := content h
  by_cases hp : present w.2.1 D A δ
  · apply le_trans (mul_le_mul_of_nonneg_left (short_general h hc hk hn _ _ G) (by positivity))
    rw [mul_left_comm,← pow_add]
    by_cases hi : w.2.1.natDegree ≤ δ
    · apply le_add_of_le_of_nonneg _ (peak_nonneg ..)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold small at hb
      exact pow_le_pow_right₀ hq (by omega)
    apply le_add_of_nonneg_of_le (by positivity)
    rw [peak,ite_eq_left ⟨ha.1,ha.2,hp⟩]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq (by omega)) (by positivity)
  rw [absent hp,abs_zero,mul_zero]
  exact add_nonneg (by positivity) (peak_nonneg ..)

lemma big_long (h : Split L a b w) (hc : IsCoprime (factor w) D)
    (hs : L.S ≠ 0) (hd : D.Monic) (hg : G.Monic) (hk : lossAt F N K)
    (hn : 2*D.natDegree+L.S.natDegree ≤ N) (hz : H+δ ≤ N)
    (hl : (G*factor w).natDegree ≤ H+δ) (hb : ¬ small h δ) (A R : F[X]) :
    (Fintype.card F:ℝ)^w.2.1.natDegree *
      |partSum D (H+δ) (H+δ) 0 (long F) L a b A R w G| ≤
      (K:ℝ)^3*(Fintype.card F:ℝ)^(2*H+δ) := by
  have h1 := min_degrees h
  have h2 := natDegree_le_of_dvd h.left_dvd h.factor_monic.ne_zero
  have h3 := natDegree_le_of_dvd h.right_dvd h.factor_monic.ne_zero
  apply le_trans (mul_le_mul_of_nonneg_left
    (full_general h hc hs hd hg hk hn hz hl A R) (by positivity))
  rw [hg.natDegree_mul h.factor_monic] at hl
  rw [mul_left_comm,← pow_add]
  unfold small at hb
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (Nat.one_le_cast.mpr Fintype.card_pos) (by omega)) (by positivity)


lemma big_difference (h : Split L a b w) (hc : IsCoprime (factor w) D)
    (hs : L.S ≠ 0) (hd : D.Monic) (hg : G.Monic) (hk : lossAt F N K)
    (hn : 2*D.natDegree+L.S.natDegree ≤ N) (hz : H+δ ≤ N) (hb : ¬ small h δ)
    (hv : ∀ x y : V F δ, (L.value a b (A+D*x.val) (-(R+D*y.val))).natDegree ≤ N) :
    (Fintype.card F:ℝ)^w.2.1.natDegree * |difference D (H+δ) δ H L a b A R w G| ≤
      ambient (Fintype.card F) K H δ + peak D w.2.1 a b A K H δ := by
  by_cases hl : (G*factor w).natDegree ≤ H+δ
  · unfold difference
    apply le_trans (mul_le_mul_of_nonneg_left (abs_sub ..) (by positivity))
    rw [mul_add]
    apply le_trans (add_le_add (big_short h hc hk hv hb G H)
      (big_long h hc hs hd hg hk hn hz hl hb A R))
    unfold ambient
    exact le_of_eq (by ring)
  rw [too_large h.im (not_le.mp hl),abs_zero,mul_zero]
  exact add_nonneg (by unfold ambient;positivity) (peak_nonneg ..)

lemma big_square (h : Split L a b w) (hc : IsCoprime (factor w) D)
    (hs : L.S ≠ 0) (hd : D.Monic) (hg : G.Monic) (hk : lossAt F N K)
    (hn : 2*D.natDegree+L.S.natDegree ≤ N) (hz : H+δ ≤ N) (hb : ¬ small h δ)
    (hv : ∀ x y : V F δ, (L.value a b (A+D*x.val) (-(R+D*y.val))).natDegree ≤ N) :
    charge w (difference D (H+δ) δ H L a b A R w G) ≤
      2*(ambient (Fintype.card F) K H δ)^2 + 2*(peak D w.2.1 a b A K H δ)^2 := by
  have h1 := pow_le_pow_left₀ (by positivity) (big_difference h hc hs hd hg hk hn hz hb hv) 2
  rw [mul_pow,sq_abs,← pow_mul,mul_comm _ 2] at h1
  apply le_trans h1
  nlinarith only [sq_nonneg (ambient (Fintype.card F) K H δ-peak D w.2.1 a b A K H δ)]

end Shell
end Central
end DswBreach.Switch
end
end

/- PeakFiber -/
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


variable {W : F[X]}

def link (D I a J : F[X]) (s : Fin k → F) (μ : F[X]) :=
  ∃ x : F[X], D ∣ I*x-μ ∧ J = X^k*x+a*PP k 1 s

omit [Fintype F] in
lemma monic_reduce (hi : I.Monic) (hm : I*J ∈ M F d) : J ∈ M F (d-I.natDegree) := by
  obtain ⟨hj,he,_⟩ := div_monic_of_mem_monicDivisors hm.1
    ((mem_monicDivisors_iff hm.1.ne_zero).mpr ⟨hi,dvd_mul_right ..⟩)
  have h₀ := mul_left_cancel₀ hi.ne_zero he
  rw [h₀] at hj
  have h1 := hm.2
  rw [hi.natDegree_mul hj] at h1
  exact ⟨hj,by omega⟩

omit [Fintype F] in
lemma present_link (hi : I.Monic) (hd : D.Monic) (he : d = δ+D.natDegree+k)
    (h : present I D (center D (I*a) μ s d) δ) :
    ∃ J ∈ M F (d-I.natDegree), link D I a J s μ := by
  obtain ⟨x,u,hu⟩ := h
  refine ⟨X^k*u+a*PP k 1 s,monic_reduce hi ?_,u,?_,rfl⟩
  · have hm := monic_word hd he (I*a) μ s x
    rw [hu] at hm
    convert hm using 1
    ring
  rw [← hu,add_sub_right_comm]
  exact dvd_add (residue ..) (dvd_mul_right ..)

omit [Fintype F] in
lemma common_link (h : link D I a J s μ) :
    common (X^k) a 0 ∣ J := by
  obtain ⟨x,_,rfl⟩ := h
  obtain ⟨h₁,h₂,_⟩ := dvd_common.mp (dvd_refl (common (X^k) a 0))
  exact dvd_add (dvd_mul_of_dvd_left h₁ _) (dvd_mul_of_dvd_left h₂ _)

omit [Fintype F] in
lemma class_link (h : link D I a J s μ) (h' : link D I a J t ν) :
    X^k / common (X^k) a 0 ∣ PP k 1 s - PP k 1 t := by
  obtain ⟨x,_,hx⟩ := h
  obtain ⟨y,_,hy⟩ := h'
  refine common_class (monic_X_pow k) ?_ (by simp)
  exact ⟨y-x,by linear_combination hy - hx⟩

omit [Fintype F] in
lemma link_unique (hd : D.Monic) (hr : D.natDegree = r) {μ ν : V F r}
    (h : link D I a J s μ.val) (h' : link D I a J s ν.val) : μ = ν := by
  obtain ⟨x,hx,he⟩ := h
  obtain ⟨y,hy,he'⟩ := h'
  have hh := mul_left_cancel₀ (monic_X_pow k).ne_zero
    (add_right_cancel (he.symm.trans he'))
  subst y
  apply Subtype.ext
  apply sub_eq_zero.mp
  refine short_zero_of_dvd hd.ne_zero hr ((V F r).sub_mem μ.property ν.property) ?_
  convert dvd_sub hy hx using 1
  ring

abbrev PairMark (W : F[X]) (k r : ℕ) := Frame W k × V F r

lemma link_count (hd : D.Monic) (hr : D.natDegree = r)
    (S : Finset (PairMark W k r)) (c : V F k) (hc : ∀ p ∈ S, baseC p.1 = c)
    (h : ∀ p ∈ S, link D I a J p.1.1.1 p.2.val) :
    S.card ≤ Fintype.card F^(common (X^k) a 0).natDegree := by
  have hp : (X : F[X])^k ∈ M F k := ⟨monic_X_pow k,natDegree_X_pow k⟩
  refine class_bound hp (mem_filter.mp (common_mem hp.1 a 0)).1
    (fun p => ⟨PP k 1 p.1.1.1,PP_mem' _ _ _⟩) ?_ ?_
  · intro p hp q hq he
    have hh : p.1.1.1 = q.1.1.1 := PP_inj (congrArg Subtype.val he)
    have hu := h p hp
    rw [hh] at hu
    exact Prod.ext (base_equal ((hc p hp).trans (hc q hq).symm) hh) (link_unique hd hr hu (h q hq))
  exact fun p hp q hq => class_link (h p hp) (h q hq)


lemma link_total (hd : D.Monic) (hr : D.natDegree = r)
    (S : Finset (PairMark W k r)) (c : V F k) (hc : ∀ p ∈ S, baseC p.1 = c)
    (h : ∀ p ∈ S, ∃ J ∈ M F m, link D I a J p.1.1.1 p.2.val) :
    S.card ≤ Fintype.card F^m := by
  rcases S.eq_empty_or_nonempty with he|⟨q,hq⟩
  · simp [he]
  let T := monics F m
  let b := common ((X : F[X])^k) a 0
  have hb : b.Monic := common_monic (monic_X_pow _) _ _
  have hT (P) (hP : P ∈ T) : P ∈ M F m := mem_monics.mp hP
  obtain ⟨J,hJ,hq'⟩ := h q hq
  have hh : b.natDegree ≤ m := (natDegree_le_of_dvd (common_link hq') hJ.1.ne_zero).trans hJ.2.le
  choose! f hf he using h
  have hcard := monic_multiples hT hb hh
  apply le_trans _ ((Nat.mul_le_mul_right (Fintype.card F^b.natDegree) hcard).trans_eq
    (by rw [← pow_add,Nat.sub_add_cancel hh]))
  refine fibre_count _ _ f _ (fun p hp => mem_filter.mpr
    ⟨mem_monics.mpr (hf p hp),common_link (he p hp)⟩) ?_
  intro Y _
  apply link_count (a := a) (I := I) (J := Y) hd hr _ c (fun p hp => hc p (mem_filter.mp hp).1)
  intro p hp
  rw [← (mem_filter.mp hp).2]
  exact he p (mem_filter.mp hp).1

lemma present_total (hi : I.Monic) (hd : D.Monic) (hr : D.natDegree = r)
    (he : d = δ+D.natDegree+k) (ha : I ∣ a)
    (S : Finset (PairMark W k r))
    (h : ∀ p ∈ S, present I D (center D a p.2.val p.1.1.1 d) δ) :
    S.card ≤ Fintype.card F^(k+(d-I.natDegree)) := by
  obtain ⟨a',rfl⟩ := ha
  rw [pow_add,← card_V,← card_univ]
  refine fibre_count _ _ (fun p => baseC p.1) _ (fun _ _ => mem_univ _) ?_
  intro c _
  exact link_total (I := I) (a := a') hd hr _ c (fun p hp => (mem_filter.mp hp).2)
    (fun p hp => present_link hi hd he (h p (mem_filter.mp hp).1))

end Shell
end Central
end DswBreach.Switch
end
end

/- PeakMass -/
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


variable {W : F[X]}
def fixedPeak (D I a b : F[X]) (K H δ d : ℕ) (p : Frame W k) (μ : V F r) :=
  peak D I a b (center D a μ.val p.1.1 d) K H δ

lemma fixedPeak_zero (hn : ¬ (I ∣ a ∧ I ∣ b)) (D : F[X]) (K H δ d : ℕ)
    (p : Frame W k) (μ : V F r) :
    fixedPeak D I a b K H δ d p μ = 0 := by
  unfold fixedPeak peak
  exact ite_eq_right fun he => hn ⟨he.1,he.2.1⟩

lemma fixedPeak_bound (hi : I.Monic) (hd : D.Monic) (hr : D.natDegree = r)
    (he : d = δ+D.natDegree+k) (ha : I ∣ a)
    (W b : F[X]) (H K : ℕ) :
    (∑ p ∈ frameOff W k, ∑ μ : V F r, (fixedPeak D I a b K H δ d p μ)^2) ≤
      (Fintype.card F:ℝ)^(k+(d-I.natDegree)) *
        ((K:ℝ)*(Fintype.card F:ℝ)^(2*H+I.natDegree))^2 := by
  let T := frameOff W k ×ˢ (univ : Finset (V F r))
  let S := T.filter fun p => present I D (center D a p.2.val p.1.1.1 d) δ
  have h1 : (S.card:ℝ) ≤ (Fintype.card F:ℝ)^(k+(d-I.natDegree)) := by
    exact_mod_cast present_total hi hd hr he ha S (fun p hp => (mem_filter.mp hp).2)
  apply le_trans _ (mul_le_mul_of_nonneg_right h1 (sq_nonneg _))
  rw [← sum_product',← nsmul_eq_mul]
  have h2 (p : PairMark W k r) (_hp : p ∈ T) (hn : p ∉ S) :
      (fixedPeak D I a b K H δ d p.1 p.2)^2 = 0 := by
    have h0 : ¬ present I D (center D a p.2.val p.1.1.1 d) δ :=
      fun h => hn (mem_filter.mpr ⟨_hp,h⟩)
    simp [fixedPeak,peak,h0]
  rw [← sum_subset (filter_subset _ T) h2]
  exact sum_le_card_nsmul _ _ _ (fun x _ => by unfold fixedPeak peak;split <;> simp;positivity)

def multiples (I : F[X]) (m : ℕ) :=
  (frequencies F m).filter fun x => I ∣ x.val

lemma multiples_card (hi : I.Monic) (hm : I.natDegree ≤ m) :
    (multiples I m).card ≤ Fintype.card F^(m-I.natDegree) := by
  apply le_trans _ (residue_exact hi hm 0).le
  exact card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _,by
    rw [sub_zero];exact (mem_filter.mp hx).2⟩

lemma restrict_pair (I : F[X]) (f : V F m → V F m → ℝ)
    (h : ∀ a b, ¬ (I ∣ a.val ∧ I ∣ b.val) → f a b = 0) :
    (∑ a ∈ frequencies F m, ∑ b ∈ frequencies F m, f a b) =
      ∑ a ∈ multiples I m, ∑ b ∈ multiples I m, f a b := by
  unfold multiples
  rw [← sum_subset (filter_subset _ (frequencies F m))
    (fun a ha hn => sum_eq_zero (fun b _ => h a b (fun hh => hn (mem_filter.mpr ⟨ha,hh.1⟩))))]
  exact sum_congr rfl fun a _ => (sum_subset (filter_subset _ (frequencies F m))
    fun b hb hn => h a b (fun hh => hn (mem_filter.mpr ⟨hb,hh.2⟩))).symm


lemma pair_mass {X : Type} (T : Finset X) {C B : ℝ} (hc : (T.card:ℝ) ≤ C) (hb : 0 ≤ B)
    (f : X → X → ℝ) (h : ∀ x ∈ T, ∀ y ∈ T, f x y ≤ B) :
    (∑ x ∈ T, ∑ y ∈ T, f x y) ≤ C^2 * B := by
  apply le_trans (sum_le_sum fun x hx => sum_le_sum (h x hx))
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,← mul_assoc,← sq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hc 2) hb

def peakRow (D I : F[X]) (K H δ d : ℕ) (p : Frame W k) (u v : Tag F m r) :=
  (fixedPeak D I u.1.val v.1.val K H δ d p u.2)^2

lemma peak_row (hi : I.Monic) (hd : D.Monic) (hr : D.natDegree = r)
    (he : d = δ+D.natDegree+k) (hm : m-r = d+1) (ht : I.natDegree ≤ d)
    (W : F[X]) (H K : ℕ) :
    overRows W k m r (peakRow D I K H δ d) ≤
      ((Fintype.card F:ℝ)^(m-r-I.natDegree))^2 * ((Fintype.card F:ℝ)^r *
        ((Fintype.card F:ℝ)^(k+(d-I.natDegree)) *
        ((K:ℝ)*(Fintype.card F:ℝ)^(2*H+I.natDegree))^2)) := by
  let f (a b : V F (m-r)) := ∑ p ∈ frameOff W k, ∑ u : V F r × V F r,
    (fixedPeak D I a.val b.val K H δ d p u.1)^2
  have hf (a b : V F (m-r)) (h : ¬ (I ∣ a.val ∧ I ∣ b.val)) : f a b = 0 := by
    simp [f,fixedPeak_zero h]
  apply le_trans (le_of_eq (sum_rows W k m r (fun a b p u =>
    (fixedPeak D I a b K H δ d p u.1)^2)))
  rw [restrict_pair I f hf]
  have ht' : ((multiples I (m-r)).card:ℝ) ≤ (Fintype.card F:ℝ)^(m-r-I.natDegree) := by
    exact_mod_cast multiples_card hi (by omega : I.natDegree ≤ m-r)
  refine pair_mass _ ht' (by positivity) _ fun a ha b _ => ?_
  simp only [f,Fintype.sum_prod_type,sum_const,card_univ,card_V,nsmul_eq_mul,Nat.cast_pow,← mul_sum]
  exact mul_le_mul_of_nonneg_left (fixedPeak_bound hi hd hr he (mem_filter.mp ha).2 W b.val H K)
    (by positivity)

end Shell
end Central
end DswBreach.Switch
end
end

/- PeakSum -/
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


variable {W : F[X]}

lemma peak_power {i : ℕ} {q : ℝ} (hq : 0 < q)
    (he : d = δ+r+k) (hm : m-r = d+1) (ht : i ≤ d) (K : ℝ) :
    (q^(m-r-i))^2 * (q^r * (q^(k+(d-i)) * (K*q^(2*H+i))^2)) =
      (1/q^i)*(K^2*q^(2*k+2*m+4*H+δ)) := by
  have h1 : i+2*(m-r-i)+r+(k+(d-i))+2*(2*H+i) = 2*k+2*m+4*H+δ := by omega
  rw [← h1]
  simp only [two_mul,pow_add]
  field_simp

def swell (D : F[X]) (K H δ d : ℕ) (p : Frame W k) (u v : Tag F m r) :=
  ∑ I ∈ through F d, peakRow D I K H δ d p u v

lemma comm_rows {X : Type} (T : Finset X) (W : F[X]) (k m r : ℕ)
    (f : X → Frame W k → Tag F m r → Tag F m r → ℝ) :
    overRows W k m r (fun p u v => ∑ x ∈ T, f x p u v) =
      ∑ x ∈ T, overRows W k m r (f x) := by
  unfold overRows
  simp_rw [sum_comm (s := testSet F m r) (t := T)]
  rw [sum_comm]

lemma peak_sum (hd : D.Monic) (hr : D.natDegree = r)
    (he : d = δ+r+k) (hm : m-r = d+1)
    (W : F[X]) (H K : ℕ) :
    overRows W k m r (swell D K H δ d) ≤
      ((d:ℝ)+1)*((K:ℝ)^2*(Fintype.card F:ℝ)^(2*k+2*m+4*H+δ)) := by
  unfold swell
  rw [comm_rows (through F d) W k m r (fun I => peakRow D I K H δ d),← through_mass F d,sum_mul]
  refine sum_le_sum fun I hi => ?_
  obtain ⟨hi,ht⟩ := mem_through.mp hi
  exact (peak_row hi hd hr (by rwa [hr]) hm ht W H K).trans_eq
    (peak_power (by positivity) he hm ht _)

lemma mark_sq (D : F[X]) (K H δ d : ℕ) (p : Frame W k)
    (u v : Tag F m r) (hi : I ∈ through F d) :
    (peak D I u.1.val v.1.val (center D u.1.val u.2.val p.1.1 d) K H δ)^2 ≤
      swell D K H δ d p u v :=
  single_le_sum (f := fun I => peakRow D I K H δ d p u v) (fun _ _ => sq_nonneg _) hi

lemma swell_nonneg (D : F[X]) (K H δ d : ℕ) (p : Frame W k) (u v : Tag F m r) :
    0 ≤ swell D K H δ d p u v := sum_nonneg fun _ _ => sq_nonneg _

end Shell
end Central
end DswBreach.Switch
end
end

/- HeavyRows -/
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


variable {W : F[X]}

def areaCharge (D : F[X]) (K H δ d : ℕ) (p : Frame W k) (u v : Tag F m r) :=
  2*(ambient (Fintype.card F) K H δ)^2 + 2*swell D K H δ d p u v

lemma area_nonneg (D : F[X]) (K H δ d : ℕ) (p : Frame W k) (u v : Tag F m r) :
    0 ≤ areaCharge D K H δ d p u v := by
  have := swell_nonneg D K H δ d p u v
  unfold areaCharge
  positivity

lemma heavy_cell (hd : D.Monic) (hr : D.natDegree = r)
    (he : d = δ+r+k) (hm : m-r = d+1) (hk : lossAt F N K)
    (hn : 2*r+k ≤ N) (hz : H+δ ≤ N) (hn' : k+d+d ≤ N)
    (p : Frame W k) (hp : p ∈ frameOff W k)
    (u v : Tag F m r) (hu : u ∈ testSet F m r)
    (hw : w ∈ (goodCuts D u.1.val v.1.val).filter (big (formAt p) u.1.val v.1.val δ))
    (hG : G ∈ monicDivisors D) :
    cell (formAt p) G D p.1.1 p.1.2 H δ d u.2.val v.2.val u.1.val v.1.val w ≤
      areaCharge D K H δ d p u v := by
  obtain ⟨hh,h,hb⟩ := mem_filter.mp hw
  have hs : shapeAt (formAt p) p.1.1 p.1.2 := ⟨(mem_filter.mp hp).2,base_shape p⟩
  have h1 : u.1.val ∈ V F (d+1) := LT_mono hm.le u.1.property
  have h2 : v.1.val ∈ V F (d+1) := LT_mono hm.le v.1.property
  have h3 : w.2.1 ∈ through F d := by
    have hn := (mem_filter.mp (mem_product.mp hu).1).2
    have h4 := (mem_lt_iff hn).mp h1
    exact mem_through.mpr ⟨h.im,(natDegree_le_of_dvd (content h).1 hn).trans (by omega)⟩
  have hg := ((mem_monicDivisors_iff hd.ne_zero).mp hG).1
  have hu' := depth hs
  apply le_trans (big_square h (mem_filter.mp hh).2 hs.1 hd hg hk (by omega) hz hb
    (fun x y => (value_degree hd (by omega) hs h1 h2 u.2.val v.2.val x y).trans hn'))
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (mark_sq D K H δ d p u v h3) (by norm_num))

lemma double_mass {X Y : Type} (T : Finset X) (S : Finset Y)
    (f : X → Y → ℝ) {A : ℝ} (ha : 0 ≤ A)
    (ht : T.card ≤ K) (hs : S.card ≤ K^3) (hf : ∀ x ∈ T, ∀ y ∈ S, f x y ≤ A) :
    (∑ x ∈ T, ∑ y ∈ S, f x y) ≤ (K:ℝ)^4 * A := by
  apply le_trans (sum_le_sum fun x hx => sum_le_sum (hf x hx))
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ ha
  exact_mod_cast (Nat.mul_le_mul ht hs).trans_eq (by ring : K*K^3=K^4)

lemma heavy_row (hd : D.Monic) (hr : D.natDegree = r)
    (he : d = δ+r+k) (hm : m-r = d+1) (hk : lossAt F N K)
    (hn : 2*r+k ≤ N) (hz : H+δ ≤ N) (hn' : k+d+d ≤ N)
    (p : Frame W k) (hp : p ∈ frameOff W k)
    {u v : Tag F m r} (hu : u ∈ testSet F m r) (hv : v ∈ testSet F m r) :
    excessAt p D H δ d u v ≤ (K:ℝ)^4 * areaCharge D K H δ d p u v := by
  have ha := (mem_filter.mp (mem_product.mp hu).1).2
  have hb := (mem_filter.mp (mem_product.mp hv).1).2
  have h1 := (mem_lt_iff ha).mp u.1.property
  have h2 := (mem_lt_iff hb).mp v.1.property
  unfold excessAt heavy
  refine double_mass _ _ _ (area_nonneg ..) (hk D hd.ne_zero (by omega))
    ((card_filter_le ..).trans (layers_card (hk _ ha (by omega)) (hk _ hb (by omega)) D)) ?_
  exact fun G hG w hw => heavy_cell hd hr he hm hk hn hz hn' p hp u v hu hw hG

end Shell
end Central
end DswBreach.Switch
end
end

/- HeavyTotal -/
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


def gross (q K : ℝ) (k m H δ d : ℕ) :=
  q^(2*k+2*m) * (2*(ambient q K H δ)^2) + 2*(((d:ℝ)+1)*(K^2*q^(2*k+2*m+4*H+δ)))

lemma gross_bound (hd : D.Monic) (hr : D.natDegree = r)
    (he : d = δ+r+k) (hm : m-r = d+1) (hk : lossAt F N K)
    (hn : 2*r+k ≤ N) (hz : H+δ ≤ N) (hn' : k+d+d ≤ N) (W : F[X]) :
    overRows W k m r (fun p => excessAt p D H δ d) ≤
      (K:ℝ)^4 * gross (Fintype.card F) K k m H δ d := by
  apply le_trans (sum_le_sum fun p hp => sum_le_sum fun u hu => sum_le_sum fun v hv =>
    heavy_row hd hr he hm hk hn hz hn' p hp hu hv)
  have h1 := const_rows (by omega : r ≤ m) W k
    (by positivity : 0 ≤ 2*(ambient (Fintype.card F) K H δ)^2)
  have h2 := peak_sum hd hr he hm W H K
  have he' := add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ) ≤ 2))
  simp only [overRows,← mul_sum] at he'
  simp only [← mul_sum,areaCharge,sum_add_distrib]
  exact mul_le_mul_of_nonneg_left he' (by positivity)

def coefficient (K N : ℝ) :=
  K^4 * (2*(K+K^3)^2 + 2*((N+1)*K^2))

def budget (H δ x M k : ℕ) :=
  4*(H+δ)+k+2*H+(δ+x)+M

lemma gross_power {q K : ℝ} (hq : 1 ≤ q) (_hk : 0 ≤ K) (hp : Ledger.Layout H δ (x₀-H) M₀)
    (he : k+2*r+1 = x₀) (hd : d = δ+r+k) (hn : d ≤ N) :
    K^4 * gross q K k (δ+x₀) H δ d ≤
      coefficient K N * q^budget H δ x₀ M₀ k := by
  have hq₀ : 0 ≤ q := by linarith
  let m := δ+x₀
  have h1 : 2*k+2*m+2*(2*H+δ) ≤ budget H δ x₀ M₀ k := by
    have := hp.spread
    unfold m budget
    omega
  have h2 : 2*k+2*m+4*H+δ ≤ budget H δ x₀ M₀ k := by omega
  rw [coefficient,mul_assoc,add_mul,gross]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine add_le_add ?_ ?_
  · apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq h1)
      (by positivity : 0 ≤ 2*(K+K^3)^2))
    unfold ambient m
    simp only [two_mul,pow_add]
    exact le_of_eq (by ring)
  rw [mul_assoc (2:ℝ),mul_assoc _ (K^2)]
  have h3 := Nat.cast_le (α := ℝ) |>.mpr hn
  gcongr

lemma normal_params (he : k+2*r+1 = x₀) (ht : Data.bound k (H+δ) x₀ ≤ N) :
    δ+x₀-r = δ+r+k+1 ∧ 2*r+k ≤ N ∧ H+δ ≤ N ∧ k+(δ+r+k)+(δ+r+k) ≤ N := by
  unfold Data.bound at ht
  omega

theorem heavy_bound (hp : Ledger.Layout H δ (x₀-H) M₀) (W : F[X])
    (he : k+2*r+1 = x₀)
    (ht : Data.bound k (H+δ) x₀ ≤ N) (hk : lossAt F N K) :
    bigTotal W H δ x₀ k r ≤
      (Fintype.card F:ℝ)^r * (coefficient K N*(Fintype.card F:ℝ)^budget H δ x₀ M₀ k) := by
  obtain ⟨hm,hn,hz,hn'⟩ := normal_params he ht
  unfold bigTotal
  apply le_trans (sum_le_card_nsmul _ _ _ (fun D _ =>
    gross_bound D.property.1 D.property.2 rfl hm hk hn hz hn' W))
  rw [card_univ,card_M,nsmul_eq_mul,Nat.cast_pow]
  exact mul_le_mul_of_nonneg_left (gross_power (Nat.one_le_cast.mpr Fintype.card_pos)
    (by positivity) hp he rfl (by omega)) (by positivity)


def squareCoeff (K N r k : ℝ) :=
  K^4*(k*((r+1)*K*factor₄ K N*((N+1)^3*K))+coefficient K N)

lemma square_bill {q K : ℝ} (hq : 1 ≤ q) (_hk : 0 ≤ K) (H δ x M k r N : ℕ) :
    K^4*(chargeAll q K N H δ x M k r+q^r*(coefficient K N*q^budget H δ x M k)) ≤
      squareCoeff K N r k * q^(budget H δ x M k + r + 6) := by
  have hq₀ : 0 ≤ q := by linarith
  have h₁ : coefficient K N*q^budget H δ x M k ≤ coefficient K N*q^(budget H δ x M k+6) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq (by omega)) (by unfold coefficient;positivity)
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left h₁ (by positivity))) (by positivity))
  unfold chargeAll overall limit squareCoeff budget
  simp only [pow_add]
  exact le_of_eq (by ring)

theorem square_estimate (hp : Ledger.Layout H δ (x₀-H) M₀) (W : F[X])
    (hx : 1 ≤ x₀) (he : k+2*r+1 = x₀)
    (hψ : ψ ≠ 1) (ht : Data.bound k (H+δ) x₀ ≤ N) (hk : lossAt F N K) :
    squareTotal W H δ x₀ k r ≤ squareCoeff K N r k *
      (Fintype.card F:ℝ)^(budget H δ x₀ M₀ k+r+6) := by
  apply le_trans (square_reduction hp W hx he hψ ht hk)
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (heavy_bound hp W he ht hk)) (by positivity))
  exact square_bill (Nat.one_le_cast.mpr Fintype.card_pos) (by positivity) ..

end Shell
end Central
end DswBreach.Switch
end
end
