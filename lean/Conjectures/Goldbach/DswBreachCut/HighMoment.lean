import Conjectures.Goldbach.DswBreachCut.MeanBand

/- Roof -/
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


namespace Roof
variable {t : Fin k → F} {W M₁ M₂ N₁ N₂ a₁ b₁ : F[X]}

def adjust (L : Form F[X]) (s t : Fin k → F) : Quad F where
  S := -L.S
  U := -(L.u*X^k-L.S*PP k 1 s)
  V' := L.v*X^k+L.S*PP k 1 t
  T := L.t*X^k*X^k+L.u*PP k 1 t*X^k-L.v*PP k 1 s*X^k-L.S*PP k 1 s*PP k 1 t

def shape (Q : Quad F) (k : ℕ) :=
  Q.S ∈ V F k ∧ -Q.U ∈ M F k ∧ Q.V' ∈ M F k ∧ Q.T ∈ V F k

omit [Fintype F] in
lemma base_shape (p : Frame W k) :
    shape (adjust (asForm p.2.val p.2.property.1) p.1.1 p.1.2) k := by
  obtain ⟨hc,he,ha,hb⟩ := (sg_prop p.2).2.2
  unfold shape adjust asForm
  dsimp only
  refine ⟨(V F k).neg_mem hc,?_,?_,?_⟩
  · rw [neg_neg,mem_M_iff_sub_X_pow_mem_V]
    convert (V F k).neg_mem ha using 1
    ring
  · rw [mem_M_iff_sub_X_pow_mem_V]
    convert he using 1
    ring
  · convert (V F k).neg_mem hb using 1
    ring

def val (Q : Quad F) (a b M₁ N₁ : F[X]) :=
  Q.S*M₁*N₁+Q.U*a*N₁+Q.V'*b*M₁+Q.T*a*b

omit [Fintype F] in
lemma adjust_val (L : Form F[X]) (s t : Fin k → F) (a b x y : F[X]) :
    val (adjust L s t) a b (X^k*x+a*PP k 1 s) (-(X^k*y)+b*PP k 1 t) =
      (X^k*X^k)*L.value a b x y := by
  simp only [val,adjust,Form.value]
  ring

variable {Q : Quad F}

omit [Fintype F] in
lemma low_monic (ha : a ∈ M F d) : a ∈ V F (d+1) :=
  (mem_lt_iff ha.1.ne_zero).mpr (by rw [ha.2];omega)

omit [Fintype F] in
lemma bounds (hq : shape Q k) :
    Q.S ∈ V F (k+1) ∧ Q.U ∈ V F (k+1) ∧ Q.V' ∈ V F (k+1) ∧ Q.T ∈ V F (k+1) :=
  ⟨LT_mono (by omega) hq.1,neg_neg Q.U ▸ (V F _).neg_mem (low_monic hq.2.1),
    low_monic hq.2.2.1,LT_mono (by omega) hq.2.2.2⟩

omit [Fintype F] in
lemma triple (hu : U ∈ V F (k+1)) (ha : a ∈ V F (d+1)) (hb : b ∈ V F i) :
    U*a*b ∈ V F (k+d+i) := by
  have h : U*a ∈ V F (k+d+1) := by rw [add_assoc]; exact mul_mem_LT _ _ _ _ hu ha
  exact mul_mem_LT _ _ _ _ h hb

omit [Fintype F] in
lemma upper (hq : shape Q k) (ha : a ∈ V F (d+1)) (hb : b ∈ V F (d+1))
    (hm : M₁ ∈ V F (d+1)) (hn : N₁ ∈ V F (d+1)) :
    val Q a b M₁ N₁ ∈ V F (k+d+(d+1)) := by
  obtain ⟨hs,hu,hv,ht⟩ := bounds hq
  exact (V F _).add_mem ((V F _).add_mem ((V F _).add_mem (triple hs hm hn)
    (triple hu ha hn)) (triple hv hb hm)) (triple ht ha hb)

omit [Fintype F] in
lemma triple_sub (hu : U ∈ V F (k+1)) (ha : a ∈ V F (d+1)) (hb : b₁ ∈ V F (d+1))
    (ha' : a-a₁ ∈ V F i) (hb' : b-b₁ ∈ V F i) :
    U*a*b-U*a₁*b₁ ∈ V F (k+d+i) := by
  rw [show U*a*b-U*a₁*b₁ = U*a*(b-b₁)+U*b₁*(a-a₁) by ring]
  exact (V F _).add_mem (triple hu ha hb') (triple hu hb ha')

omit [Fintype F] in
lemma val_sub (hq : shape Q k) (ha : a ∈ V F (d+1)) (hb : b ∈ V F (d+1))
    (hm : M₁ ∈ V F (d+1)) (hn' : N₂ ∈ V F (d+1)) (hb' : b₁ ∈ V F (d+1))
    (hm' : M₂ ∈ V F (d+1)) (ha₀ : a-a₁ ∈ V F i) (hb₀ : b-b₁ ∈ V F i)
    (hm₀ : M₁-M₂ ∈ V F i) (hn₀ : N₁-N₂ ∈ V F i) :
    val Q a b M₁ N₁-val Q a₁ b₁ M₂ N₂ ∈ V F (k+d+i) := by
  obtain ⟨hs,hu,hv,ht⟩ := bounds hq
  have h := (V F _).add_mem ((V F _).add_mem ((V F _).add_mem
    (triple_sub hs hm hn' hm₀ hn₀) (triple_sub hu ha hn' ha₀ hn₀))
    (triple_sub hv hb hm' hb₀ hm₀)) (triple_sub ht ha hb' ha₀ hb₀)
  convert h using 1
  unfold val
  ring

end Roof
end DswBreach.Switch
end
end

/- ShortLift -/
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


namespace Roof
variable {t : Fin k → F} {W M₁ M₂ N₁ N₂ a₁ b₁ : F[X]}

variable {Q p : F[X]}

lemma origin (he : Affine Q D A p E) :
    ∃ w : V F Q.natDegree, p+Q*E = A+D*w.val := by
  by_contra! h
  let f (X : F[X]) : ℝ := if p+Q*E = X then 1 else 0
  have hh (w : V F Q.natDegree) : f (A+D*w.val) = 0 := ite_eq_right (h w)
  have hv := he Q.natDegree 0 (by omega) f
  have hz (x : V F 0) : f (p+Q*(E+D*x.val)) = 1 := by
    rw [(mem_V_zero_iff F).mp x.property,mul_zero,add_zero]
    exact ite_eq_left rfl
  simp only [hh,hz,ite_self,sum_const_zero,sum_const,card_univ,card_V,pow_zero,one_smul] at hv
  exact zero_ne_one hv

omit [Fintype F] in
lemma center_mod (D : F[X]) (d : ℕ)
    (a μ : F[X]) (s : Fin k → F) :
    X^k * center D a μ s d + a*PP k 1 s =
      X^d + Polynomial.modByMonic (cutLeft a μ s d) (D*X^k) := by
  let J := D*X^k
  have h : J ∣ Polynomial.modByMonic (cutLeft a μ s d) J - cutLeft a μ s d :=
    dvd_modByMonic_sub _ _
  have hv : X^k ∣ X^d + Polynomial.modByMonic (cutLeft a μ s d) J - a*PP k 1 s := by
    have hw := (dvd_mul_left (X^k) D).trans h
    convert (dvd_add hw (dvd_mul_left (X^k) μ)) using 1
    unfold cutLeft
    ring
  rw [center,← eq_sub_iff_add_eq]
  have ht := (X^d + Polynomial.modByMonic (cutLeft a μ s d) J - a*PP k 1 s).modByMonic_add_div (X^k)
  rw [(modByMonic_eq_zero_iff_dvd (monic_X_pow k)).mpr hv,zero_add] at ht
  exact ht

omit [Fintype F] in
lemma low_mod (hd : D.Monic) (d : ℕ)
    (a μ : F[X]) (s : Fin k → F) :
    X^k * center D a μ s d + a*PP k 1 s - X^d ∈ V F (k+D.natDegree) := by
  rw [center_mod D d,add_sub_cancel_left]
  have h := small_mod (hd.mul (monic_X_pow k)) rfl (cutLeft a μ s d)
  rwa [hd.natDegree_mul (monic_X_pow k),natDegree_X_pow,add_comm] at h

omit [Fintype F] in
lemma low_affine (hd : D.Monic) (d : ℕ)
    (h : a+b=x+y) (μ : F[X]) (s : Fin k → F) :
    center D a μ s d + center D b μ s d = center D x μ s d + center D y μ s d := by
  let J := D*X^k
  let f (a : F[X]) := Polynomial.modByMonic (cutLeft a μ s d) J
  have hm : J.Monic := hd.mul (monic_X_pow k)
  have hf (a) : f a ∈ V F J.natDegree := small_mod hm rfl _
  have hv (a) : J ∣ f a - cutLeft a μ s d := dvd_modByMonic_sub _ _
  have he : f a + f b = f x + f y := by
    apply sub_eq_zero.mp
    apply short_zero_of_dvd hm.ne_zero rfl ((V F _).sub_mem
      ((V F _).add_mem (hf a) (hf b)) ((V F _).add_mem (hf x) (hf y)))
    have hh := dvd_sub (dvd_add (hv a) (hv b)) (dvd_add (hv x) (hv y))
    convert hh using 1
    unfold cutLeft
    linear_combination PP k 1 s*h
  apply mul_left_cancel₀ (monic_X_pow k).ne_zero
  unfold f J at he
  linear_combination center_mod D d a μ s + center_mod D d b μ s -
    center_mod D d x μ s - center_mod D d y μ s - PP k 1 s*h + he


lemma origin_unique (hq : Q.Monic) (hc : IsCoprime D Q) {A₁ A₂ p₁ p₂ E₁ E₂ : F[X]}
    (ha : Affine Q D A₁ p₁ E₁) (hb : Affine Q D A₂ p₂ E₂)
    {A₃ A₄ p₃ p₄ E₃ E₄ : F[X]} (hx : Affine Q D A₃ p₃ E₃) (hy : Affine Q D A₄ p₄ E₄)
    (hA : A₁+A₂=A₃+A₄) (hp : p₁+p₂=p₃+p₄) : E₁+E₂=E₃+E₄ := by
  obtain ⟨a,ha⟩ := origin ha
  obtain ⟨b,hb⟩ := origin hb
  obtain ⟨x,hx⟩ := origin hx
  obtain ⟨y,hy⟩ := origin hy
  have hh : Q*(E₁+E₂-(E₃+E₄)) = D*(a.val+b.val-(x.val+y.val)) := by
    linear_combination ha+hb-hx-hy+hA-hp
  have hv : Q ∣ a.val+b.val-(x.val+y.val) := hc.symm.dvd_of_dvd_mul_left
    (by rw [← hh]; exact dvd_mul_right Q _)
  have he := short_zero_of_dvd hq.ne_zero rfl ((V F _).sub_mem
    ((V F _).add_mem a.property b.property) ((V F _).add_mem x.property y.property)) hv
  rw [he,mul_zero] at hh
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hq.ne_zero)

end Roof
end DswBreach.Switch
end
end

/- RoofBlock -/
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


namespace Roof
variable {t : Fin k → F} {W M₁ M₂ N₁ N₂ a₁ b₁ : F[X]}

variable (h : Split L a b w)
def horizontal := w.2.1*h.U*h.C
def vertical := w.2.1*h.U*w.1

def change (u v : F[X]) : Split L (horizontal h*u) (vertical h*v) w where
  U := h.U
  C := h.C
  u := u
  v := v
  adj := h.adj
  bm := h.bm
  im := h.im
  um := h.um
  cm := h.cm
  bs := h.bs
  cs := h.cs
  cw := h.cw
  au := rfl
  bv := rfl

omit [Fintype F] in
lemma horizontal_monic : (horizontal h).Monic := (h.im.mul h.um).mul h.cm
omit [Fintype F] in
lemma vertical_monic : (vertical h).Monic := (h.im.mul h.um).mul h.bm

structure Block (D μ ν : F[X]) (s t : Fin k → F) (d : ℕ) where
  e : F[X] → F[X]
  y₀ : F[X] → F[X]
  he : ∀ u, Affine h.left D (center D (horizontal h*u) μ s d) (w.2.1*(h.adj.α*u)) (e u)
  hy : ∀ v, Affine h.right (-D) (-(center D (vertical h*v) ν t d)) (w.2.1*(h.adj.β*v)) (y₀ v)
  cp : IsCoprime (factor w) D

lemma exists_block (hc : IsCoprime (factor w) D)
    (μ ν : F[X]) (s t : Fin k → F) (d : ℕ) : Nonempty (Block h D μ ν s t d) := by
  have hx (u : F[X]) := parameter h.left_monic (hc.symm.of_isCoprime_of_dvd_right h.left_dvd)
    (center D (horizontal h*u) μ s d) (w.2.1*(h.adj.α*u))
  have hy (v : F[X]) := parameter h.right_monic
    (hc.symm.of_isCoprime_of_dvd_right h.right_dvd).neg_left
    (-(center D (vertical h*v) ν t d)) (w.2.1*(h.adj.β*v))
  choose e he using hx
  choose y₀ hb using hy
  exact ⟨⟨e,y₀,he,hb,hc⟩⟩

namespace Block

variable {h : Split L a b w} (p : Block h D μ ν s t d)

def params (u v : F[X]) : Parameters (change h u v) D (center D (horizontal h*u) μ s d)
    (center D (vertical h*v) ν t d) where
  E := p.e u
  Y := p.y₀ v
  e := p.he u
  y := p.hy v

def family (u v : F[X]) (x : V F i) (y : V F j) :=
  (p.params (u+x.val) (v+y.val)).quad

lemma e_affine (hd : D.Monic) (u₀ : F[X]) :
    Reciprocal.aff (fun x : V F i => p.e (u₀+x.val)) := by
  intro x y
  apply origin_unique h.left_monic (p.cp.symm.of_isCoprime_of_dvd_right h.left_dvd)
    (p.he _) (p.he _) (p.he _) (p.he _)
  · apply low_affine hd
    simp only [Submodule.coe_add,Submodule.coe_zero]
    ring
  simp only [Submodule.coe_add,Submodule.coe_zero]
  ring

lemma y_affine (hd : D.Monic) (v₀ : F[X]) :
    Reciprocal.aff (fun x : V F j => p.y₀ (v₀+x.val)) := by
  intro x y
  apply origin_unique h.right_monic (p.cp.symm.of_isCoprime_of_dvd_right h.right_dvd).neg_left
    (p.hy _) (p.hy _) (p.hy _) (p.hy _)
  · rw [← neg_add,← neg_add]
    apply congrArg Neg.neg
    apply low_affine hd
    simp only [Submodule.coe_add,Submodule.coe_zero]
    ring
  simp only [Submodule.coe_add,Submodule.coe_zero]
  ring

def chart (hd : D.Monic) (u v : F[X]) :
    Reciprocal.Chart h.adj.N (p.family (i := i) (j := j) u v) D where
  c := u
  d := v
  e x := p.e (u+x.val)
  y₀ y := p.y₀ (v+y.val)
  he := p.e_affine hd u
  hy := p.y_affine hd v
  param x y := (p.params (u+x.val) (v+y.val)).value


def M₀ (u : F[X]) := X^k*(w.2.1*(h.adj.α*u)+h.left*p.e u)+horizontal h*u*PP k 1 s
def N₀ (v : F[X]) := -(X^k*(w.2.1*(h.adj.β*v)+h.right*p.y₀ v))+vertical h*v*PP k 1 t
def leadL (_ : Block h D μ ν s t d) := X^k*D*h.left
def leadR (_ : Block h D μ ν s t d) := X^k*D*h.right
def first (u x : F[X]) := p.M₀ u+p.leadL*x
def last (v y : F[X]) := p.N₀ v+p.leadR*y
def divisor (_ : Block h D μ ν s t d) := X^k*X^k*(w.2.1*factor w)

lemma leadL_monic (hd : D.Monic) : p.leadL.Monic :=
  ((monic_X_pow k).mul hd).mul h.left_monic

lemma leadR_monic (hd : D.Monic) : p.leadR.Monic :=
  ((monic_X_pow k).mul hd).mul h.right_monic

lemma divisor_monic : p.divisor.Monic :=
  ((monic_X_pow k).mul (monic_X_pow k)).mul (h.im.mul h.factor_monic)

lemma leadL_degree (hd : D.Monic) :
    p.leadL.natDegree = k+D.natDegree+h.left.natDegree := by
  rw [leadL,((monic_X_pow k).mul hd).natDegree_mul h.left_monic,
    (monic_X_pow k).natDegree_mul hd,natDegree_X_pow]

lemma leadR_degree (hd : D.Monic) :
    p.leadR.natDegree = k+D.natDegree+h.right.natDegree := by
  rw [leadR,((monic_X_pow k).mul hd).natDegree_mul h.right_monic,
    (monic_X_pow k).natDegree_mul hd,natDegree_X_pow]

lemma divisor_degree : p.divisor.natDegree = k+k+(w.2.1.natDegree+(factor w).natDegree) := by
  rw [divisor,((monic_X_pow k).mul (monic_X_pow k)).natDegree_mul (h.im.mul h.factor_monic),
    (monic_X_pow k).natDegree_mul (monic_X_pow k),natDegree_X_pow,h.im.natDegree_mul h.factor_monic]

lemma first_eq (u v x : F[X]) :
    p.first u x = X^k*(change h u v).row (p.e u+D*x)+horizontal h*u*PP k 1 s := by
  simp only [first,M₀,leadL,Split.row,Split.point,Split.left,change]
  ring

lemma last_eq (u v y : F[X]) :
    p.last v y = -(X^k*(change h u v).col (p.y₀ v+ -D*y))+vertical h*v*PP k 1 t := by
  simp only [last,N₀,leadR,Split.col,Split.other,Split.right,change]
  ring

lemma bridge (hs : L.S ≠ 0) (u v x y : F[X]) :
    val (adjust L s t) (horizontal h*u) (vertical h*v) (p.first u x) (p.last v y) =
      p.divisor*(p.params u v).quad.eval x y := by
  rw [p.first_eq u v,p.last_eq u v,adjust_val,(change h u v).scale hs,
    (p.params u v).value,divisor,mul_assoc (X^k*X^k)]
  rfl

end Block
end Roof
end DswBreach.Switch
end
end

/- RoofDegree -/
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


namespace Roof
variable {t : Fin k → F} {W M₁ M₂ N₁ N₂ a₁ b₁ : F[X]}

namespace Block
variable {h : Split L a b w} (p : Block h D μ ν s t d) {u v : F[X]}

lemma M₀_low (hd : D.Monic) (u : F[X]) : p.M₀ u - X^d ∈ V F p.leadL.natDegree := by
  obtain ⟨x,hx⟩ := origin (p.he u)
  rw [M₀,hx,p.leadL_degree hd]
  have hm := LT_mono (Nat.le_add_right (k+D.natDegree) h.left.natDegree)
    (low_mod hd d (horizontal h*u) μ s)
  have h1 := (monic_X_pow k (R := F)).mul hd
  have hh := (mul_lt_iff h1.ne_zero _ h.left.natDegree).mpr x.property
  rw [(monic_X_pow k).natDegree_mul hd,natDegree_X_pow,add_comm] at hh
  convert (V F _).add_mem hm hh using 1
  ring

lemma N₀_low (hd : D.Monic) (v : F[X]) : p.N₀ v - X^d ∈ V F p.leadR.natDegree := by
  obtain ⟨x,hx⟩ := origin (p.hy v)
  rw [N₀,hx,p.leadR_degree hd]
  have hm := LT_mono (Nat.le_add_right (k+D.natDegree) h.right.natDegree)
    (low_mod hd d (vertical h*v) ν t)
  have h1 := (monic_X_pow k (R := F)).mul hd
  have hh := (mul_lt_iff h1.ne_zero _ h.right.natDegree).mpr x.property
  rw [(monic_X_pow k).natDegree_mul hd,natDegree_X_pow,add_comm] at hh
  convert (V F _).add_mem hm hh using 1
  ring

lemma first_mem (hd : D.Monic) (hi : i+p.leadL.natDegree ≤ d) (u : F[X]) (x : V F i) :
    p.first u x.val ∈ M F d := by
  rw [mem_M_iff_sub_X_pow_mem_V,first,add_sub_right_comm]
  exact (V F _).add_mem (LT_mono (by omega) (p.M₀_low hd u))
    (LT_mono hi ((mul_lt_iff (p.leadL_monic hd).ne_zero _ _).mpr x.property))

lemma last_mem (hd : D.Monic) (hj : j+p.leadR.natDegree ≤ d) (v : F[X]) (y : V F j) :
    p.last v y.val ∈ M F d := by
  rw [mem_M_iff_sub_X_pow_mem_V,last,add_sub_right_comm]
  exact (V F _).add_mem (LT_mono (by omega) (p.N₀_low hd v))
    (LT_mono hj ((mul_lt_iff (p.leadR_monic hd).ne_zero _ _).mpr y.property))

def shapeAt (L : Form F[X]) (s t : Fin k → F) := L.S ≠ 0 ∧ shape (adjust L s t) k

lemma height (hd : D.Monic) (hs : shapeAt L s t) (hi : i+p.leadL.natDegree ≤ d)
    (hj : j+p.leadR.natDegree ≤ d) (hu : horizontal h*u ∈ V F (d+1))
    (hv : vertical h*v ∈ V F (d+1)) (he : k+d+d ≤ z+n+p.divisor.natDegree) :
    (p.params u v).quad.height i j z n := by
  intro e
  apply (mul_lt_iff p.divisor_monic.ne_zero _ (z+n+1)).mp
  rw [Quad.atPoint,← p.bridge hs.1]
  exact LT_mono (by omega) (upper hs.2 hu hv (low_monic (p.first_mem hd hi u e.1))
    (low_monic (p.last_mem hd hj v e.2)))


lemma left_coefficient (hs : L.S ≠ 0) (u v : F[X]) :
    p.divisor * (p.params u v).quad.V' =
      ((adjust L s t).S*p.N₀ v+(adjust L s t).V'*(vertical h*v))*p.leadL := by
  have h1 := p.bridge hs u v 1 0
  have h0 := p.bridge hs u v 0 0
  simp only [Quad.eval,first,last,val] at h1 h0
  linear_combination h0-h1

lemma right_coefficient (hs : L.S ≠ 0) (u v : F[X]) :
    p.divisor * (p.params u v).quad.U =
      ((adjust L s t).S*p.M₀ u+(adjust L s t).U*(horizontal h*u))*p.leadR := by
  have h1 := p.bridge hs u v 0 1
  have h0 := p.bridge hs u v 0 0
  simp only [Quad.eval,first,last,val] at h1 h0
  linear_combination h0-h1

lemma cross_coefficient (hs : L.S ≠ 0) (u v : F[X]) :
    p.divisor * (p.params u v).quad.S =
      (adjust L s t).S*(p.leadL*p.leadR) := by
  have h1 := p.bridge hs u v 1 0
  have h2 := p.bridge hs u v 0 1
  have h0 := p.bridge hs u v 0 0
  have h3 := p.bridge hs u v 1 1
  simp only [Quad.eval,first,last,val] at h1 h0 h2 h3
  linear_combination h1+h2-h0-h3

lemma cross_degree (hd : D.Monic) (hs : L.S ≠ 0) (u v : F[X]) :
    p.divisor.natDegree+(p.params u v).quad.S.natDegree =
      L.S.natDegree+(p.leadL.natDegree+p.leadR.natDegree) := by
  have h := congrArg Polynomial.natDegree (p.cross_coefficient hs u v)
  rw [natDegree_mul p.divisor_monic.ne_zero ((p.params u v).s_ne hd hs),
    natDegree_mul (show (adjust L s t).S ≠ 0 from neg_ne_zero.mpr hs)
      ((p.leadL_monic hd).mul (p.leadR_monic hd)).ne_zero,
    (p.leadL_monic hd).natDegree_mul (p.leadR_monic hd),adjust,natDegree_neg] at h
  exact h

lemma linear_degree (hd : D.Monic) (hs : shapeAt L s t) (hi : p.leadL.natDegree ≤ d)
    (hj : p.leadR.natDegree ≤ d) (hu : horizontal h*u ∈ V F (d+1))
    (hv : vertical h*v ∈ V F (d+1)) :
    p.divisor*(p.params u v).quad.V' ∈ V F (k+(d+1)+p.leadL.natDegree) ∧
    p.divisor*(p.params u v).quad.U ∈ V F (k+(d+1)+p.leadR.natDegree) := by
  have hM : p.M₀ u ∈ M F d :=
    (mem_M_iff_sub_X_pow_mem_V F).mpr (LT_mono hi (p.M₀_low hd u))
  have hN : p.N₀ v ∈ M F d :=
    (mem_M_iff_sub_X_pow_mem_V F).mpr (LT_mono hj (p.N₀_low hd v))
  obtain ⟨ha,hb,hc,_⟩ := bounds hs.2
  rw [p.left_coefficient hs.1,p.right_coefficient hs.1]
  constructor
  · rw [mul_comm _ p.leadL]
    exact (mul_lt_iff (p.leadL_monic hd).ne_zero _ _).mpr
      ((V F _).add_mem (mul_mem_LT _ _ _ _ ha (low_monic hN)) (mul_mem_LT _ _ _ _ hc hv))
  rw [mul_comm _ p.leadR]
  exact (mul_lt_iff (p.leadR_monic hd).ne_zero _ _).mpr
    ((V F _).add_mem (mul_mem_LT _ _ _ _ ha (low_monic hM)) (mul_mem_LT _ _ _ _ hb hu))


lemma deficit (hd : D.Monic) (hs : shapeAt L s t) (hi : i+p.leadL.natDegree ≤ d)
    (hj : j+p.leadR.natDegree ≤ d) (hu : horizontal h*u ∈ V F (d+1))
    (hv : vertical h*v ∈ V F (d+1)) (he : k+d+d ≤ z+n+p.divisor.natDegree) :
    (p.params u v).quad.Deficit i j z (n-i) (n-j) := by
  have h₁ := p.cross_degree hd hs.1 u v
  have h₂ := (mem_lt_iff hs.1).mp (show L.S ∈ V F k from neg_neg L.S ▸
    (V F k).neg_mem (show -L.S ∈ V F k from hs.2.1))
  obtain ⟨hl,hr⟩ := p.linear_degree hd hs (by omega) (by omega) hu hv
  refine ⟨(mul_lt_iff p.divisor_monic.ne_zero _ _).mp (LT_mono (by omega) hr),
    (mul_lt_iff p.divisor_monic.ne_zero _ _).mp (LT_mono (by omega) hl),by omega,by omega⟩

lemma same_band (hd : D.Monic) (hs : shapeAt L s t) (hi : i+p.leadL.natDegree ≤ d)
    (hj : j+p.leadR.natDegree ≤ d) (hu : horizontal h*u ∈ V F (d+1))
    (hv : vertical h*v ∈ V F (d+1)) {u₁ v₁ : F[X]} (hv₁ : vertical h*v₁ ∈ V F (d+1))
    (hl : p.leadL.natDegree ≤ l) (hr : p.leadR.natDegree ≤ l)
    (h₁ : horizontal h*u-horizontal h*u₁ ∈ V F l) (h₂ : vertical h*v-vertical h*v₁ ∈ V F l)
    (he : k+d+l ≤ z+p.divisor.natDegree) :
    (p.params u v).quad.band i j z = (p.params u₁ v₁).quad.band i j z := by
  ext e
  rw [Quad.band,Quad.band,mem_filter,mem_filter]
  refine and_congr_right fun _ => ?_
  unfold Quad.atPoint
  apply Quad.same_height
  apply (mul_lt_iff p.divisor_monic.ne_zero _ _).mp
  rw [mul_sub,← p.bridge hs.1,← p.bridge hs.1]
  have hm : p.first u e.1.val - p.first u₁ e.1.val ∈ V F l := by
    rw [first,first,add_sub_add_right_eq_sub]
    apply LT_mono hl
    simpa using (V F _).sub_mem (p.M₀_low hd u) (p.M₀_low hd u₁)
  have hn : p.last v e.2.val - p.last v₁ e.2.val ∈ V F l := by
    rw [last,last,add_sub_add_right_eq_sub]
    apply LT_mono hr
    simpa using (V F _).sub_mem (p.N₀_low hd v) (p.N₀_low hd v₁)
  exact LT_mono he (val_sub hs.2 hu hv (low_monic (p.first_mem hd hi u e.1))
    (low_monic (p.last_mem hd hj v₁ e.2)) hv₁ (low_monic (p.first_mem hd hi u₁ e.1)) h₁ h₂ hm hn)

end Block
end Roof
end DswBreach.Switch
end
end

/- TopRows -/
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


namespace Roof
variable {t : Fin k → F} {W M₁ M₂ N₁ N₂ a₁ b₁ : F[X]}

variable {Q : Quad F}
omit [Fintype F] in
lemma monic_tail (ha : a ∈ M F k) (hb : b ∈ V F k) : a-b ∈ M F k := by
  rw [mem_M_iff_sub_X_pow_mem_V,sub_right_comm]
  exact (V F _).sub_mem ((mem_M_iff_sub_X_pow_mem_V F).mp ha) hb

omit [Fintype F] in
lemma forced_coeff (hs : shape Q k) (hn : N₁ ∈ M F d) (hb : b ∈ V F (d+1)) :
    -(Q.U*N₁+Q.T*b) ∈ M F (k+d) := by
  rw [show -(Q.U*N₁+Q.T*b) = (-Q.U)*N₁ - b*Q.T by ring]
  apply monic_tail
  · exact ⟨hs.2.1.1.mul hn.1,by rw [hs.2.1.1.natDegree_mul hn.1,hs.2.1.2,hn.2]⟩
  rw [add_comm k]
  exact mul_mem_LT _ _ _ _ hb hs.2.2.2

omit [Fintype F] in
lemma forced_diff (hs : shape Q k) (hn : N₁ ∈ M F d) (hb : b ∈ V F (d+1))
    (hm : M₁-M₂ ∈ V F l)
    (he : val Q a b M₁ N₁ - val Q a₁ b M₂ N₁ ∈ V F (l+(k+d))) :
    a-a₁ ∈ V F l := by
  have h := forced_coeff hs hn hb
  have hh : Q.S*N₁+Q.V'*b ∈ V F (k+d+1) := by
    rw [add_assoc]
    obtain ⟨hz,_,hv,_⟩ := bounds hs
    exact (V F _).add_mem (mul_mem_LT _ _ _ _ hz (low_monic hn)) (mul_mem_LT _ _ _ _ hv hb)
  apply (mul_lt_iff h.1.ne_zero _ _).mp
  rw [h.2,add_comm l]
  rw [add_comm l] at he
  convert (V F _).sub_mem (mul_mem_LT _ _ _ _ hh hm) he using 1
  unfold val
  ring

namespace Block
variable {h : Split L a b w} (p : Block h D μ ν s t d) {u u₁ v v₁ : F[X]}

lemma first_diff (hd : D.Monic) (hl : p.leadL.natDegree ≤ l) (u u₁ x : F[X]) :
    p.first u x-p.first u₁ x ∈ V F l := by
  rw [first,first,add_sub_add_right_eq_sub]
  apply LT_mono hl
  simpa using (V F _).sub_mem (p.M₀_low hd u) (p.M₀_low hd u₁)

lemma last_diff (hd : D.Monic) (hr : p.leadR.natDegree ≤ l) (v v₁ y : F[X]) :
    p.last v y-p.last v₁ y ∈ V F l := by
  rw [last,last,add_sub_add_right_eq_sub]
  apply LT_mono hr
  simpa using (V F _).sub_mem (p.N₀_low hd v) (p.N₀_low hd v₁)

lemma high_forced (hd : D.Monic) (hs : shapeAt L s t)
    (hj : j+p.leadR.natDegree ≤ d) (hv : vertical h*v ∈ V F (d+1))
    (hl : p.leadL.natDegree ≤ l+(horizontal h).natDegree)
    (hk : z+p.divisor.natDegree ≤ l+(horizontal h).natDegree+(k+d))
    {x : F[X]} {y : V F j}
    (hu : (p.params u v).quad.eval x y.val ∈ V F z)
    (hu' : (p.params u₁ v).quad.eval x y.val ∈ V F z) :
    u-u₁ ∈ V F l := by
  apply (mul_lt_iff (horizontal_monic h).ne_zero _ _).mp
  rw [mul_sub]
  apply forced_diff hs.2 (p.last_mem hd hj v y) hv (p.first_diff hd hl u u₁ x)
  rw [p.bridge hs.1,p.bridge hs.1,← mul_sub]
  exact LT_mono hk ((mul_lt_iff p.divisor_monic.ne_zero _ _).mpr ((V F _).sub_mem hu hu'))


lemma high_count (hd : D.Monic) (hs : shapeAt L s t)
    (hj : j+p.leadR.natDegree ≤ d) (hv : vertical h*v ∈ V F (d+1))
    (hl : p.leadL.natDegree ≤ l+(horizontal h).natDegree)
    (hk : z+p.divisor.natDegree ≤ l+(horizontal h).natDegree+(k+d))
    (x : F[X]) (y : V F j) (m : ℕ) :
    ((univ : Finset (V F m)).filter fun a =>
      (p.params a.val v).quad.eval x y.val ∈ V F z).card ≤ Fintype.card F^l := by
  let Z := (univ : Finset (V F m)).filter fun a =>
      (p.params a.val v).quad.eval x y.val ∈ V F z
  have h1 (u) (hu : u ∈ Z) (u₁) (hu₁ : u₁ ∈ Z) : u.val-u₁.val ∈ V F l :=
    p.high_forced hd hs hj hv hl hk (mem_filter.mp hu).2 (mem_filter.mp hu₁).2
  have h := Reciprocal.small_image (f := fun u : V F m => u.val) h1
  rwa [card_image_of_injective _ Subtype.val_injective] at h

lemma low_average (hd : D.Monic) (hs : shapeAt L s t)
    (hj : j+p.leadR.natDegree ≤ d) (hv : vertical h*v ∈ V F (d+1))
    (hl : p.leadL.natDegree ≤ l+(horizontal h).natDegree)
    (hk : z+p.divisor.natDegree ≤ l+(horizontal h).natDegree+(k+d))
    (i m : ℕ) :
    (∑ a : V F m, (((p.params a.val v).quad.lows i j z).card:ℝ)) ≤
      (Fintype.card F:ℝ)^(i+j+l) := by
  simp only [Quad.lows,← sum_boole]
  rw [sum_comm]
  have h1 (e : V F i × V F j) : (∑ a : V F m, if
      (p.params a.val v).quad.eval e.1.val e.2.val ∈ V F z then (1:ℝ) else 0) ≤
      (Fintype.card F:ℝ)^l := by
    rw [sum_boole]
    exact_mod_cast p.high_count hd hs hj hv hl hk e.1.val e.2 m
  apply le_trans (sum_le_card_nsmul _ _ _ (fun e _ => h1 e))
  rw [nsmul_eq_mul,card_univ,Fintype.card_prod,card_V,card_V,← pow_add,Nat.cast_pow,← pow_add]


lemma low_cover (hd : D.Monic) (hs : shapeAt L s t) (hi : i+p.leadL.natDegree ≤ d)
    (hj : j+p.leadR.natDegree ≤ d) (hu : horizontal h*u ∈ V F (d+1))
    (hv : vertical h*v ∈ V F (d+1)) (hv₁ : vertical h*v₁ ∈ V F (d+1))
    (hl : p.leadL.natDegree ≤ l) (hr : p.leadR.natDegree ≤ l)
    (h₁ : horizontal h*u-horizontal h*u₁ ∈ V F l)
    (h₂ : vertical h*v-vertical h*v₁ ∈ V F l)
    (he : k+d+l ≤ z+p.divisor.natDegree) (hz : n < z) :
    (p.params u v).quad.band i j n ⊆ (p.params u₁ v₁).quad.lows i j z := by
  intro e he'
  have hx := (mem_filter.mp ((p.params u v).quad.band_sub _ _ _ he')).2
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  have h₃ : (p.params u v).quad.eval e.1.val e.2.val -
      (p.params u₁ v₁).quad.eval e.1.val e.2.val ∈ V F z := by
    apply (mul_lt_iff p.divisor_monic.ne_zero _ _).mp
    rw [mul_sub,← p.bridge hs.1,← p.bridge hs.1]
    exact LT_mono he (val_sub hs.2 hu hv (low_monic (p.first_mem hd hi u e.1))
      (low_monic (p.last_mem hd hj v₁ e.2)) hv₁ (low_monic (p.first_mem hd hi u₁ e.1)) h₁ h₂
      (p.first_diff hd hl u u₁ _) (p.last_diff hd hr v v₁ _))
  simpa using (V F z).sub_mem (LT_mono hz hx) h₃

end Block
end Roof
end DswBreach.Switch
end
end

/- BandLayout -/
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


namespace Roof
variable {t : Fin k → F} {W M₁ M₂ N₁ N₂ a₁ b₁ : F[X]}

namespace Block
variable {h : Split L a b w} (p : Block h D μ ν s t d) {u v : F[X]}

variable {τ e : ℕ}

structure Layout (i j z n : ℕ) : Prop where
  li : i+p.leadL.natDegree = d
  lj : j+p.leadR.natDegree = d
  ceiling : k+d+d = z+n+p.divisor.natDegree

structure Layer (i j z n τ e m r : ℕ) extends Layout p i j z n where
  drop : e ≤ min i j
  lower : τ+e ≤ n
  ha : m+e+(horizontal h).natDegree = d+1
  hb : r+e+(vertical h).natDegree = d+1

def saved (e k s : ℕ) := e-(k-s)-2

variable {p}

lemma Layout.cross (a : p.Layout i j z n) (hd : D.Monic) (hs : L.S ≠ 0) (u v : F[X]) :
    k+((p.params u v).quad.S.natDegree+i+j) = L.S.natDegree+(z+n) := by
  have h1 := p.cross_degree hd hs u v
  have h2 := a.ceiling
  have h3 := a.li
  have h4 := a.lj
  omega

lemma Layer.top (a : p.Layer i j z n τ e m r) (hd : D.Monic) (hs : shapeAt L s t)
    (u v : F[X]) :
    (((p.params u v).quad.band i j (z+τ)).card:ℝ) ≤
      ((i:ℝ)+1)*(Fintype.card F:ℝ)^(i+j-saved e k L.S.natDegree) := by
  have hcross := a.toLayout.cross hd hs.1 u v
  have h1 := a.lower
  obtain ⟨h2,h3⟩ := le_min_iff.mp a.drop
  have h4 := (p.params u v).s_ne hd hs.1
  let q := (p.params u v).quad
  apply le_trans (q.band_exp h4 i j z τ)
  refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (Nat.one_le_cast.mpr Fintype.card_pos) ?_)
    (by positivity)
  unfold Quad.bandExp saved
  unfold q
  omega

lemma Layer.hull (a : p.Layer i j z n τ e m r)
    (u : V F (m+e)) (x : V F m) :
    horizontal h*(u.val+x.val) ∈ V F (d+1) := by
  exact LT_mono a.ha.le ((mul_lt_iff (horizontal_monic h).ne_zero _ _).mpr
    ((V F _).add_mem u.property (LT_mono (by omega) x.property)))

lemma Layer.hull' (a : p.Layer i j z n τ e m r)
    (v : V F (r+e)) (y : V F r) :
    vertical h*(v.val+y.val) ∈ V F (d+1) := by
  exact LT_mono a.hb.le ((mul_lt_iff (vertical_monic h).ne_zero _ _).mpr
    ((V F _).add_mem v.property (LT_mono (by omega) y.property)))

lemma Layer.stable (a : p.Layer i j z n τ e m r) (hd : D.Monic) (hs : shapeAt L s t)
    (u : V F (m+e)) (v : V F (r+e)) (x : V F m) (y : V F r) :
    (p.family u.val v.val x y).Stable i j (τ-(n-i)) (τ-(n-j)) (z+τ) := by
  have h1 := p.deficit hd hs a.li.le a.lj.le (a.hull u x) (a.hull' v y) a.ceiling.le
  have h2 := a.lower
  exact (p.family u.val v.val x y).deficit_stable h1 (by omega)

lemma Layer.cover (a : p.Layer i j z n τ e m r) (hd : D.Monic) (hs : shapeAt L s t)
    (u : V F (m+e)) (v : V F (r+e)) (x : V F m) (y : V F r) :
    (p.family u.val v.val x y).band i j (z+τ) ⊆
      (p.params u.val v.val).quad.lows i j (z+n+1-e) := by
  have hA := a.ha
  have hB := a.hb
  have h0 := a.ceiling
  have h1 := a.li
  have h2 := a.lj
  obtain ⟨h3,h4⟩ := le_min_iff.mp a.drop
  have h5 := a.lower
  refine p.low_cover hd hs h1.le h2.le (a.hull u x) (a.hull' v y)
    (LT_mono hB.le ((mul_lt_iff (vertical_monic h).ne_zero _ _).mpr v.property))
    (l := d+1-e) (by omega) (by omega) ?_ ?_ (by omega) (by omega)
  · rw [mul_add,add_sub_cancel_left]
    exact LT_mono (by omega) ((mul_lt_iff (horizontal_monic h).ne_zero _ _).mpr x.property)
  rw [mul_add,add_sub_cancel_left]
  exact LT_mono (by omega) ((mul_lt_iff (vertical_monic h).ne_zero _ _).mpr y.property)


open FruitG1.Collapse Reciprocal

lemma Layer.mean (a : p.Layer i j z n τ e m r) (hd : D.Monic) (hs : shapeAt L s t)
    (v : V F (r+e)) :
    (∑ u : V F (m+e), (((p.params u.val v.val).quad.lows i j (z+n+1-e)).card:ℝ)) ≤
      (Fintype.card F:ℝ)^(i+j+m) := by
  have hA := a.ha
  have hB := a.hb
  have h0 := a.ceiling
  have h1 := a.li
  have h2 := a.lj
  have h3 := a.lower
  obtain ⟨h4,h5⟩ := le_min_iff.mp a.drop
  exact p.low_average hd hs h2.le
    (LT_mono hB.le ((mul_lt_iff (vertical_monic h).ne_zero _ _).mpr v.property))
    (by omega) (by omega) i _

def charge (q K : ℝ) (g D n τ i j m r : ℕ) :=
  debit K q m r g D τ (g+τ-(τ-(n-i))) (g+τ-(τ-(n-j)))

lemma charge_nonneg (q K : ℝ) (hq : 0 ≤ q) (g D n τ i j m r : ℕ) :
    0 ≤ charge q K g D n τ i j m r := by unfold charge debit; positivity

variable {N : ℕ} {ψ : AddChar F ℂ}
lemma Layer.local_bound (a : p.Layer i j z n τ e m r) (hd : D.Monic) (hs : shapeAt L s t)
    (hg : G.Monic) (hψ : ψ ≠ 1) (hk : lossAt F N K) (ht : L.S.natDegree ≤ N)
    (hn : G.natDegree+τ ≤ N) (u : V F (m+e)) (v : V F (r+e)) :
    (Fintype.card F:ℝ)^(2*(G.natDegree+τ)) *
      (∑ x : V F m, ∑ y : V F r, ((p.family u.val v.val x y).osc G i j z τ)^2) ≤
      (((i:ℝ)+1)*(Fintype.card F:ℝ)^(i+j-saved e k L.S.natDegree)) *
        (((p.params u.val v.val).quad.lows i j (z+n+1-e)).card:ℝ) *
          charge (Fintype.card F) K G.natDegree D.natDegree n τ i j m r := by
  have h1 := a.lower
  have hs' : h.adj.N.S ∣ L.S := ⟨h.U,h.adj.base.trans (mul_comm ..)⟩
  have h2 := (natDegree_le_of_dvd hs' hs.1).trans ht
  exact osc_energy h.adj.N hk hg (Parameters.nonzero_s h hs.1) h2 hn hd hψ
    (p.chart hd u.val v.val) (by omega) (by omega) (by omega) (by omega)
    (a.stable hd hs u v) (a.cover hd hs u v)
    (fun x y => a.top hd hs (u.val+x.val) (v.val+y.val))

end Block
end Roof
end DswBreach.Switch
end
end

/- GlobalBand -/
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


namespace Roof
variable {t : Fin k → F} {W M₁ M₂ N₁ N₂ a₁ b₁ : F[X]}

namespace Block
variable {h : Split L a b w} (p : Block h D μ ν s t d) {u v : F[X]}

open FruitG1.Collapse Reciprocal
variable {p} {N τ e : ℕ} {ψ : AddChar F ℂ}

lemma shift_full (m e : ℕ) (x : V F m) (f : F[X] → ℝ) :
    (∑ u : V F (m+e), f (u.val+x.val)) = ∑ u : V F (m+e), f u.val :=
  Equiv.sum_comp (Equiv.addRight (⟨x.val,LT_mono (Nat.le_add_right m e) x.property⟩ :
    V F (m+e))) (fun u => f u.val)

lemma translate_all (m r e : ℕ) (f : F[X] → F[X] → ℝ) :
    (∑ v : V F (r+e), ∑ u : V F (m+e), ∑ x : V F m, ∑ y : V F r,
      f (u.val+x.val) (v.val+y.val)) =
      (Fintype.card F:ℝ)^(m+r) * ∑ u : V F (m+e), ∑ v : V F (r+e), f u.val v.val := by
  have hh (v : V F (r+e)) (x : V F m) (y : V F r) :
      (∑ u : V F (m+e), f (u.val+x.val) (v.val+y.val)) =
        ∑ u : V F (m+e), f u.val (v.val+y.val) := shift_full m e x (fun s => f s (v.val+y.val))
  have he (x : V F m) (y : V F r) :
      (∑ v : V F (r+e), ∑ u : V F (m+e), f (u.val+x.val) (v.val+y.val)) =
        ∑ u : V F (m+e), ∑ v : V F (r+e), f u.val v.val := by
    simp_rw [hh]
    rw [sum_comm]
    exact sum_congr rfl fun u _ => shift_full _ _ y (f u.val)
  simp_rw [sum_point (univ : Finset (V F m)) (i := r+e) (j := m+e),
    sum_point (univ : Finset (V F r)) (i := r+e) (j := m+e)]
  simp only [he,sum_const,nsmul_eq_mul,card_univ,card_V,Nat.cast_pow,pow_add,mul_assoc]

def tax (q K : ℝ) (i j k s n τ e m r g D : ℕ) :=
  ((i:ℝ)+1)*q^(i+j-saved e k s) * q^(i+j+m) *
    charge q K g D n τ i j m r * q^(r+e)

lemma Layer.sum_layer (a : p.Layer i j z n τ e m r) (hd : D.Monic) (hs : shapeAt L s t)
    (hg : G.Monic) (hψ : ψ ≠ 1) (hk : lossAt F N K) (ht : L.S.natDegree ≤ N)
    (hn : G.natDegree+τ ≤ N) (v : V F (r+e)) :
    (Fintype.card F:ℝ)^(2*(G.natDegree+τ)) *
      (∑ u : V F (m+e), ∑ x : V F m, ∑ y : V F r, ((p.family u.val v.val x y).osc G i j z τ)^2) ≤
      ((i:ℝ)+1)*(Fintype.card F:ℝ)^(i+j-saved e k L.S.natDegree) *
        (Fintype.card F:ℝ)^(i+j+m) * charge (Fintype.card F) K G.natDegree D.natDegree n τ i j m r := by
  rw [mul_sum]
  apply le_trans (sum_le_sum fun u _ => a.local_bound hd hs hg hψ hk ht hn u v)
  simp only [← sum_mul,← mul_sum]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (a.mean hd hs v) (by positivity))
    (charge_nonneg _ _ (by positivity) ..)

theorem Layer.global (a : p.Layer i j z n τ e m r) (hd : D.Monic) (hs : shapeAt L s t)
    (hg : G.Monic) (hψ : ψ ≠ 1) (hk : lossAt F N K) (ht : L.S.natDegree ≤ N)
    (hn : G.natDegree+τ ≤ N) :
    (Fintype.card F:ℝ)^(2*(G.natDegree+τ)) * ((Fintype.card F:ℝ)^(m+r) *
      ∑ u : V F (m+e), ∑ v : V F (r+e), ((p.params u.val v.val).quad.osc G i j z τ)^2) ≤
      tax (Fintype.card F) K i j k L.S.natDegree n τ e m r G.natDegree D.natDegree := by
  rw [← translate_all m r e (fun u v => ((p.params u v).quad.osc G i j z τ)^2),mul_sum]
  apply le_trans (sum_le_card_nsmul _ _ _ (fun v _ => a.sum_layer hd hs hg hψ hk ht hn v))
  rw [card_univ,card_V,nsmul_eq_mul,Nat.cast_pow,tax,mul_comm]

end Block
end Roof
end DswBreach.Switch
end
end

/- LayerPower -/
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


namespace Roof
variable {t : Fin k → F} {W M₁ M₂ N₁ N₂ a₁ b₁ : F[X]}

namespace Block
variable {h : Split L a b w} (p : Block h D μ ν s t d) {u v : F[X]}

open FruitG1.Collapse Reciprocal
variable {p} {N τ e : ℕ} {ψ : AddChar F ℂ}

variable {g c σ h₁ h₂ : ℕ}

def aliases (g n τ D i j : ℕ) :=
  width D (g+τ-(τ-(n-i))) (g+τ-(τ-(n-j)))

def cutting (i j n τ : ℕ) := min (min i j) (n-τ)

lemma width_form (D u v : ℕ) : width D u v = max (u+v) (max u v + D) := by
  unfold width
  omega

lemma plus_form (g n τ i : ℕ) : g+τ-(τ-(n-i)) = g + min τ (n-i) := by omega

lemma max_form (n τ i j : ℕ) :
    max (min τ (n-i)) (min τ (n-j)) = min τ (n-min i j) := by omega

lemma aliases_le (g D n i j : ℕ) (ht : τ ≤ n) :
    aliases g n τ D i j + n ≤ aliases g n n D i j + τ + cutting i j n τ := by
  unfold aliases cutting
  rw [width_form,width_form,plus_form,plus_form,plus_form,plus_form]
  simp only [max_add_add_left,max_form]
  omega

lemma saved_le (s k e : ℕ) : e+saved e k s+(k-s)+2 ≥ 2*e := by unfold saved;omega

def enough (i j k s n m r g D c : ℕ) :=
  2*(i+j)+m+r+2*aliases g n n D i j+(g+n+n-m)+(g+n+n-r)+(k-s)+2 ≤ 2*(g+n)+c

lemma power_step (ht : τ ≤ n) (he : e = cutting i j n τ)
    (h : enough i j k σ n (m+e) (r+e) g h₁ c) :
    (i+j-saved e k σ)+(i+j+m) +
      ((g+τ+τ-m)+(g+τ+τ-r)+m+r+2*aliases g n τ h₁ i j) + (r+e) ≤
        2*(g+τ)+(m+r)+c := by
  have ha := aliases_le g h₁ n i j ht
  rw [← he] at ha
  have hs := saved_le σ k e
  have hh : e ≤ min i j ∧ e ≤ n-τ := by rw [he]; exact ⟨min_le_left ..,min_le_right ..⟩
  have h1 : g+τ+τ-m ≤ g+n+n-(m+e) := by omega
  have h2 : g+τ+τ-r ≤ g+n+n-(r+e) := by omega
  have h3 : saved e k σ ≤ i+j := by unfold saved;omega
  unfold enough at h
  omega

def layerCost (q K : ℝ) (i n c : ℕ) :=
  ((i:ℝ)+1)*4*((n:ℝ)+1)*K^10 * q^c

lemma tax_power {q K : ℝ} (hq : 1 ≤ q) (_hK : 0 ≤ K)
    (ht : τ ≤ n) (he : e = cutting i j n τ)
    (h : enough i j k σ n (m+e) (r+e) g h₁ c) :
    tax q K i j k σ n τ e m r g h₁ ≤ q^(2*(g+τ)) * (q^(m+r)*layerCost q K i n c) := by
  have hq0 : 0 ≤ q := by linarith
  have hp := pow_le_pow_right₀ hq (power_step ht he h)
  have ha : (τ:ℝ)+1 ≤ (n:ℝ)+1 := by exact add_le_add_left (Nat.cast_le.mpr ht) _
  have hb := mul_le_mul_of_nonneg_left ha (by positivity : (0:ℝ) ≤ ((i:ℝ)+1)*4*K^10)
  have hh := mul_le_mul hb hp (by positivity) (by positivity)
  unfold aliases at hh
  unfold tax charge debit layerCost
  simp only [pow_add] at hh ⊢
  convert hh using 1 <;> ring

end Block
end Roof
end DswBreach.Switch
end
end

/- HighMoment -/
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


namespace Roof
variable {t : Fin k → F} {W M₁ M₂ N₁ N₂ a₁ b₁ : F[X]}

namespace Block
variable {h : Split L a b w} (p : Block h D μ ν s t d) {u v : F[X]}

open FruitG1.Collapse Reciprocal
variable {p} {N τ e : ℕ} {ψ : AddChar F ℂ}

variable {c : ℕ}

lemma Layer.bound (a : p.Layer i j z n τ e m r) (hd : D.Monic) (hs : shapeAt L s t)
    (hg : G.Monic) (hψ : ψ ≠ 1) (hk : lossAt F N K) (ht : L.S.natDegree ≤ N)
    (hn : G.natDegree+n ≤ N) (he : e = cutting i j n τ)
    (hb : enough i j k L.S.natDegree n (m+e) (r+e) G.natDegree D.natDegree c) :
    (∑ u : V F (m+e), ∑ v : V F (r+e), ((p.params u.val v.val).quad.osc G i j z τ)^2) ≤
      layerCost (Fintype.card F) K i n c := by
  have hτ := (Nat.le_add_right _ e).trans a.lower
  have hq : (1:ℝ) ≤ Fintype.card F := Nat.one_le_cast.mpr Fintype.card_pos
  have h1 := (a.global hd hs hg hψ hk ht (by omega)).trans
    (tax_power hq (by positivity) hτ he hb)
  exact le_of_mul_le_mul_left (le_of_mul_le_mul_left h1 (by positivity)) (by positivity)

lemma Layout.bound (a : p.Layout i j z n) (hd : D.Monic) (hs : shapeAt L s t)
    (hg : G.Monic) (hψ : ψ ≠ 1) (hk : lossAt F N K) (ht : L.S.natDegree ≤ N)
    (hn : G.natDegree+n ≤ N) (hτ : τ ≤ n)
    (hA : m+(horizontal h).natDegree = d+1) (hB : r+(vertical h).natDegree = d+1)
    (hx : min i j ≤ min m r)
    (hb : enough i j k L.S.natDegree n m r G.natDegree D.natDegree c) :
    (∑ u : V F m, ∑ v : V F r, ((p.params u.val v.val).quad.osc G i j z τ)^2) ≤
      layerCost (Fintype.card F) K i n c := by
  let e := cutting i j n τ
  have he : e ≤ min i j := min_le_left ..
  have he' : e ≤ n-τ := min_le_right ..
  have hu := Nat.sub_add_cancel (he.trans (hx.trans (min_le_left ..)))
  have hv := Nat.sub_add_cancel (he.trans (hx.trans (min_le_right ..)))
  have hh : p.Layer i j z n τ e (m-e) (r-e) :=
    ⟨a,he,by omega,by rw [hu,hA],by rw [hv,hB]⟩
  have ht' := hh.bound hd hs hg hψ hk ht hn rfl (c := c) (by rw [hu,hv];exact hb)
  rwa [hu,hv] at ht'

lemma cauchy_layer (Q : Quad F) (G : F[X]) (i j z n : ℕ) :
    (Q.high G i j z n)^2 ≤ ((n:ℝ)+1) *
      (∑ τ ∈ range (n+1), (Q.osc G i j z τ)^2) := by
  simpa [Quad.high] using sum_mul_sq_le_sq_mul_sq (range (n+1)) (fun _ => (1:ℝ)) (Q.osc G i j z)

def highCost (q K : ℝ) (i n c : ℕ) :=
  ((n:ℝ)+1)*(((n:ℝ)+1)*layerCost q K i n c)

theorem Layout.high_bound (a : p.Layout i j z n) (hd : D.Monic) (hs : shapeAt L s t)
    (hg : G.Monic) (hψ : ψ ≠ 1) (hk : lossAt F N K) (ht : L.S.natDegree ≤ N)
    (hn : G.natDegree+n ≤ N)
    (hA : m+(horizontal h).natDegree = d+1) (hB : r+(vertical h).natDegree = d+1)
    (hx : min i j ≤ min m r)
    (hb : enough i j k L.S.natDegree n m r G.natDegree D.natDegree c) :
    (∑ u : V F m, ∑ v : V F r, ((p.params u.val v.val).quad.high G i j z n)^2) ≤
      highCost (Fintype.card F) K i n c := by
  apply le_trans (sum_le_sum fun u _ => sum_le_sum fun v _ =>
    cauchy_layer (p.params u.val v.val).quad G i j z n)
  simp only [← mul_sum]
  rw [sum_point,highCost]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans (sum_le_card_nsmul _ _ _ (fun τ hτ =>
    a.bound hd hs hg hψ hk ht hn (Nat.le_of_lt_succ (mem_range.mp hτ)) hA hB hx hb))
  rw [card_range,nsmul_eq_mul,Nat.cast_succ]

end Block
end Roof
end DswBreach.Switch
end
end
