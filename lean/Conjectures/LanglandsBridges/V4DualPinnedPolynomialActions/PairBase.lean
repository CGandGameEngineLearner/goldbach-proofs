import Conjectures.LanglandsBridges.V4DualPinnedPolynomialActions.GraphKernel
import Conjectures.LanglandsBridges.V4DualPinnedPolynomialActions.Eliminate
import Conjectures.LanglandsBridges.V4DualPinnedPolynomialActions.TorusDirect

namespace PinPair
noncomputable section
open Orbit4 PinnedJet PinBundle PinnedPatch PinLocal PinRigidity PinKernel PinWord
variable {k A I : Type} [Field k] [Group A] {n r : ℕ} {G : Subgroup (Sq k n)ˣ}
    {w : Fin n → Xr r} {R : Finset (Xr r × Xr r)} {Δ : Finset (Xr r)}
    {B : LAut r} {s : Xr r}
    {U V : I → k → A} {D : Subgroup A}

def row (z : G) : Arr n k := fun i j => z.val.val i j
def m (p : A →* G) (z : A) : Sq k n := (p z).val.val
def diag (p : A →* G) (z : A) : Fin n → k := fun i => m p z i i

lemma mmul (p : A →* G) (x y : A) : m p (x*y) = m p x * m p y := by
  unfold m
  rw [map_mul]
  rfl

lemma mone (p : A →* G) : m p 1 = 1 := by
  unfold m
  rw [map_one]
  rfl

lemma lower_mul {l : Fin n → ℤ} {L R : Sq k n} (hl : Lower l L) (hr : Lower l R) :
    Lower l (L*R) := by
  intro i j hij
  rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [hl i i le_rfl,hr i j hij]
    simp
  intro t _ ht
  rcases le_or_gt (l i) (l t) with h|h
  · simp [hl i t h,Ne.symm ht]
  · have htj := h.trans_le hij
    have hne : t ≠ j := fun e => htj.ne (congrArg l e)
    simp [hr t j htj.le,hne]

lemma lower_tri {l : Fin n → ℤ} {L : Sq k n} (hl : Lower l L) : tri l (fun i j => L i j) := by
  constructor
  · intro i
    simp [hl i i le_rfl]
  intro i j h hij
  simp [hl i j hij,h]

lemma lower_family (p : A →* G) {l : Fin n → ℤ}
    (hi : ∀ i a, (U i a)⁻¹ = U i (-a))
    (hu : ∀ i a, Lower l (m p (U i a))) :
    ∀ z ∈ family U, Lower l (m p z) := by
  intro z hz
  refine Subgroup.closure_induction_right (s := values U)
    (p := fun z _ => Lower l (m p z)) ?_ ?_ ?_ hz
  · rw [mone]
    exact fun i j _ => Matrix.one_apply
  · rintro x _ _ ⟨i,a,rfl⟩ hx
    rw [mmul]
    exact lower_mul hx (hu i a)
  · rintro x _ _ ⟨i,a,rfl⟩ hx
    rw [hi,mmul]
    exact lower_mul hx (hu i (-a))

lemma upper_family (p : A →* G) {l : Fin n → ℤ}
    (hi : ∀ i a, (U i a)⁻¹ = U i (-a))
    (hu : ∀ i a, Upper l (m p (U i a))) :
    ∀ z ∈ family U, Lower l (m p z).transpose := by
  intro z hz
  have he : Lower (-l) (m p z) := lower_family p hi (by
    intro i a j t h
    exact hu i a j t (neg_le_neg_iff.mp h)) z hz
  intro i j h
  rw [Matrix.transpose_apply,he j i (neg_le_neg h)]
  simp [eq_comm]

lemma along_poly {Y : k → G} (hy : ∃ P, Along Y P) (i j : Fin n) :
    ∃ P : Polynomial k, ∀ a, (Y a).val.val i j = P.eval a := by
  obtain ⟨P,hP⟩ := hy
  let f := P (true,i,j)
  refine ⟨MvPolynomial.uniqueAlgEquiv k Unit f,?_⟩
  intro a
  have h (q : LinePoly k) : (MvPolynomial.uniqueAlgEquiv k Unit q).eval a =
      MvPolynomial.eval (fun _ => a) q := by
    induction q using MvPolynomial.induction_on with
    | C c =>
      change Polynomial.eval a (MvPolynomial.eval₂ Polynomial.C (fun _ => Polynomial.X)
        (MvPolynomial.C c : LinePoly k)) = _
      rw [MvPolynomial.eval₂_C,Polynomial.eval_C,MvPolynomial.eval_C]
    | add p q hp hq => rw [map_add,Polynomial.eval_add,hp,hq,map_add]
    | mul_X q i hq =>
      rw [map_mul,Polynomial.eval_mul,hq,map_mul,MvPolynomial.eval_X]
      have he : MvPolynomial.uniqueAlgEquiv k Unit (MvPolynomial.X i) = Polynomial.X :=
        MvPolynomial.eval₂_X _ _ _
      rw [he,Polynomial.eval_X]
  rw [h]
  exact (hP (fun _ => a) (true,i,j)).symm

lemma regular (p : A →* G) (h : ∀ i, ∃ P, Along (p ∘ V i) P) (a b : Fin n) :
    Regular V (fun z => m p z a b) := by
  intro x y j
  choose f hf using along_poly (h j)
  have he (t : k) (i l : Fin n) : m p (V j t) i l = (f i l).eval t := hf i l t
  refine ⟨∑ i, (∑ l, Polynomial.C (m p x a l) * f l i) * Polynomial.C (m p y i b),?_⟩
  intro t
  simp only [mmul,Matrix.mul_apply,he,Polynomial.eval_finsetSum,Polynomial.eval_mul,
    Polynomial.eval_C]

lemma stage (p : A →* G) (l : Fin n → ℤ) (h : Rules D U V)
    (hd : ∀ d ∈ D, m p d = Matrix.diagonal (diag p d))
    (hl : ∀ i a, Lower l (m p (V i a)))
    (hr : ∀ i a, Upper l (m p (U i a)))
    (hv : ∀ i, ∃ P, Along (p ∘ V i) P) :
    Stage D U V l (diag p) Finset.univ (fun _ => 1) (fun z i j => m p z i j) := by
  refine ⟨regular p hv,?_⟩
  intro x hx d hd' y hy
  refine ⟨_,_,lower_tri (lower_family p h.invV hl x hx),
    lower_tri (upper_family p h.invU hr y hy),?_⟩
  intro i j
  rw [mmul,mmul,hd _ hd',one_mul,Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.transpose_apply,form]

lemma tor_mul (w : Fin n → Xr r) (t u : Fin r → kˣ) :
    tor w (t*u) = tor w t * tor w u := by
  change PinMatrix.T w (t*u) = PinMatrix.T w t * PinMatrix.T w u
  simp only [PinMatrix.T, PinMatrix.ev_mul, Units.val_mul, Matrix.diagonal_mul_diagonal]

lemma tor_one (w : Fin n → Xr r) : tor w (1 : Fin r → kˣ) = 1 := by
  simp [tor]

lemma tor_inv {g : G} {t : Fin r → kˣ} (h : g.val.val = tor w t) :
    (g⁻¹).val.val = tor w t⁻¹ := by
  change g.val.inv = tor w t⁻¹
  exact left_inv_eq_right_inv g.val.inv_val (by rw [h,← tor_mul,mul_inv_cancel,tor_one])

def pairedT (G : Subgroup (Sq k n)ˣ) (w : Fin n → Xr r) (B : LAut r) : Subgroup (G × G) where
  carrier := {d | ∃ t : Fin r → kˣ, d.1.val.val = tor w t ∧
    d.2.val.val = tor (fun i => B⁻¹ (w i)) t}
  one_mem' := ⟨1,(tor_one w).symm,(tor_one _).symm⟩
  mul_mem' := by
    rintro d y ⟨t,ht,ht'⟩ ⟨u,hu,hu'⟩
    refine ⟨t*u,?_,?_⟩
    · change d.1.val.val * y.1.val.val = _
      rw [ht,hu,tor_mul]
    · change d.2.val.val * y.2.val.val = _
      rw [ht',hu',tor_mul]
  inv_mem' := by
    rintro d ⟨t,ht,ht'⟩
    exact ⟨t⁻¹,tor_inv ht,tor_inv ht'⟩

abbrev fstP (G : Type) [Group G] : G × G →* G := MonoidHom.fst G G
abbrev sndP (G : Type) [Group G] : G × G →* G := MonoidHom.snd G G

lemma get_diag {z : G} {t : Fin r → kˣ} (h : z.val.val = tor w t) :
    z.val.val = Matrix.diagonal (fun i => z.val.val i i) := by
  rw [h]
  simp [tor]

lemma first_ne {d : G × G} (hd : d ∈ pairedT G w B) (i : Fin n) :
    diag (fstP G) d i ≠ 0 := by
  obtain ⟨t,ht,_⟩ := hd
  change d.1.val.val i i ≠ 0
  rw [ht,tor,Matrix.diagonal_apply_eq]
  exact Units.ne_zero _

lemma second_monomial (hg : Model G w R) (B : LAut r) (j : Fin n) :
    ∃ e : Fin n → ℤ, ∀ d ∈ pairedT G w B,
      diag (sndP G) d j = ∏ i, diag (fstP G) d i ^ e i := by
  obtain ⟨e,he⟩ := hg.2.2.2.1 (B⁻¹ (w j))
  refine ⟨e,?_⟩
  rintro d ⟨t,ht,ht'⟩
  change d.2.val.val j j = ∏ i, d.1.val.val i i ^ e i
  rw [ht,ht']
  simp only [tor,Matrix.diagonal_apply_eq]
  have hz : PinMatrix.ev t (B⁻¹ (w j)) =
      ∏ i, (PinMatrix.ev t (w i)) ^ e i := by
    rw [show B⁻¹ (w j) = (fun a => ∑ i, e i * w i a) from funext he]
    exact PinMatrix.ev_prod_lemma Finset.univ w e t
  have hd := congrArg Units.val hz
  simpa only [PinMatrix.ev,Units.coe_prod,Units.val_zpow_eq_zpow_val] using hd

variable {P Q : I → k → G × G}
def groupOf (w : Fin n → Xr r) (B : LAut r) (P Q : I → k → G × G) :=
  Subgroup.closure (gens (pairedT G w B) P Q)

theorem pivot [IsAlgClosed k] (hg : Model G w R)
    (s : Xr r) (h : Rules (pairedT G w B) P Q)
    (hl : ∀ i a, Lower (height w s) (Q i a).1.val.val ∧ Lower (height w s) (Q i a).2.val.val)
    (hr : ∀ i a, Upper (height w s) (P i a).1.val.val ∧ Upper (height w s) (P i a).2.val.val)
    (hv : ∀ i, (∃ p, Along (fun a => (Q i a).1) p) ∧ (∃ p, Along (fun a => (Q i a).2) p))
    (y : G) (hy : (1,y) ∈ groupOf w B P Q) : Pivot (height w s) (Matrix.toLin' y.val.val) := by
  have hf := stage (fstP G) (height w s) h (by
    rintro d ⟨t,ht,_⟩
    exact get_diag (z := d.1) ht)
    (fun i a => (hl i a).1) (fun i a => (hr i a).1) (fun i => (hv i).1)
  have hs := stage (sndP G) (height w s) h (by
    rintro d ⟨t,_,ht⟩
    exact get_diag (z := d.2) ht)
    (fun i a => (hl i a).2) (fun i a => (hr i a).2) (fun i => (hv i).2)
  have h1 (i j : Fin n) : m (fstP G) (1,y) i j = if i = j then 1 else 0 :=
    Matrix.one_apply
  exact pivot_of_rows (kernel_pivot (z := ((1 : G),y)) h hy hf hs h1 (fun _ hd => first_ne hd)
    (second_monomial hg B))

/-- The second projection always contains the torus, even if it has not yet
been shown surjective. This suffices to normalize the vertical kernel. -/
theorem torus_second (hg : Model G w R) (B : LAut r) {t : Fin r → kˣ} {g : G}
    (ht : g.val.val = tor w t) : ∃ x : G, (x,g) ∈ pairedT G w B := by
  obtain ⟨x,hx,he⟩ := hg.2.2.2.2.1 (pushT B t)
  refine ⟨⟨x,hx⟩,pushT B t,he,?_⟩
  change g.val.val = tor (fun i => B⁻¹ (w i)) (pushT B t)
  rw [push_tor]
  have h : (fun i => B (B⁻¹ (w i))) = w := by
    funext i
    exact B.apply_symm_apply _
  rw [h,ht]

theorem paired_grading [IsAlgClosed k] (hg : Model G w R) (s : Xr r)
    (B : LAut r) (P Q : I → k → G × G) :
    Grading (natural (PinGraph.fiber (groupOf w B P Q))) (height w s) (powers (k := k)) := by
  let J := groupOf w B P Q
  let N := PinGraph.fiber J
  refine ⟨powers_sep,?_⟩
  intro t y
  let u : Fin r → kˣ := fun j => t ^ s j
  obtain ⟨g0,hg0,hval⟩ := hg.2.2.2.2.1 u
  let g : G := ⟨g0,hg0⟩
  obtain ⟨x,hx⟩ := torus_second hg B (g := g) (t := u) hval
  have hxg : (x,g) ∈ J := Subgroup.subset_closure (Or.inl hx)
  have hmem : g⁻¹ * y.val * g ∈ N := by
    have hy : ((1 : G),y.val) ∈ J := y.property
    change (1,g⁻¹ * y.val * g) ∈ J
    simpa using J.mul_mem (J.mul_mem (J.inv_mem hxg) hy) hxg
  let z : N := ⟨_,hmem⟩
  have heq : y.val * g = g * z.val := by
    change y.val * g = g * (g⁻¹ * y.val * g)
    rw [← mul_assoc g,mul_inv_cancel_left]
  have hmat : y.val.val.val * g.val.val = g.val.val * z.val.val.val :=
    congrArg (fun b : G => b.val.val) heq
  have hscale : scale (height w s) (powers t) = Matrix.toLin' g.val.val := by
    apply LinearMap.ext
    intro v
    funext i
    change _ = (Matrix.mulVec g0.val v) i
    rw [hval,tor,Matrix.mulVec_diagonal]
    have H : (∏ j, u j ^ w i j) = t ^ height w s i := by
      unfold u height
      simp_rw [← zpow_mul,mul_comm (s _)]
      exact PinMatrix.prod_zpow_sum _ _ _
    rw [H]
    rfl
  refine ⟨z,?_⟩
  intro v
  rw [hscale]
  change Matrix.toLin' y.val.val.val (Matrix.toLin' g.val.val v) =
    Matrix.toLin' g.val.val (Matrix.toLin' z.val.val.val v)
  rw [← Matrix.toLin'_mul_apply,← Matrix.toLin'_mul_apply,hmat]

theorem unipotent [IsAlgClosed k] (hg : Model G w R)
    (s : Xr r) (h : Rules (pairedT G w B) P Q)
    (hl : ∀ i a, Lower (height w s) (Q i a).1.val.val ∧ Lower (height w s) (Q i a).2.val.val)
    (hr : ∀ i a, Upper (height w s) (P i a).1.val.val ∧ Upper (height w s) (P i a).2.val.val)
    (hv : ∀ i, (∃ p, Along (fun a => (Q i a).1) p) ∧ (∃ p, Along (fun a => (Q i a).2) p))
    (y : G) (hy : (1,y) ∈ groupOf w B P Q) : (y.val.val-1)^n = 0 := by
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_pow,map_sub,Matrix.toLin'_one,map_zero]
  exact PinKernel.unipotent (paired_grading hg s B P Q)
    (fun z => pivot hg s h hl hr hv z.val z.property) ⟨y,hy⟩

end
end PinPair
