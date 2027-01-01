import Mathlib
import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.Bruhat
import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.Coroots
import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.Flags

/- Dual root data, Weyl group representatives and conjugation in the normalizer. -/

section
noncomputable section
namespace SatakeData
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WC
variable {k : Type} [Field k] {n r : ℕ}
abbrev Lattice (r : ℕ) := Fin r → ℤ
abbrev Bi (n : ℕ) := Bool × Fin n × Fin n

def pairing (a b : Lattice r) := ∑ i, a i * b i
def chi (z : Fin r → kˣ) (a : Lattice r) : kˣ := ∏ i, z i ^ a i
def tor (w : Fin n → Lattice r) (z : Fin r → kˣ) :=
  Matrix.diagonal fun i => (chi z (w i)).val
def coord (a b : M k n) (i : Bi n) := if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
def vanish (G : Subgroup (M k n)ˣ) (p : MvPolynomial (Bi n) k) :=
  ∀ g ∈ G, MvPolynomial.eval (coord g.val g.inv) p = 0
def pin (G : Subgroup (M k n)ˣ) (w : Fin n → Lattice r) (a : Lattice r) (t : M k n) :=
  t ≠ 0 ∧ (∀ i j, t i j ≠ 0 → w i - w j = a) ∧
  ∀ f : MvPolynomial (Bi n) k, vanish G f →
    (MvPolynomial.eval₂ (Polynomial.C : k →+* Polynomial k)
      (fun i => Polynomial.C (coord (1 : M k n) 1 i) +
        (Polynomial.X : Polynomial k) * Polynomial.C (coord t (-t) i)) f).coeff 1 = 0
def root (G : Subgroup (M k n)ˣ) (w : Fin n → Lattice r) (a : Lattice r) :=
  a ≠ 0 ∧ ∃ t, pin G w a t
def model (G : Subgroup (M k n)ˣ) (w : Fin n → Lattice r)
    (D : Finset (Lattice r × Lattice r)) :=
  (∀ f h, vanish G (f*h) → vanish G f ∨ vanish G h) ∧
  (∀ g : (M k n)ˣ, (∀ f, vanish G f → MvPolynomial.eval (coord g.val g.inv) f = 0) → g ∈ G) ∧
  (∀ N : Subgroup G, N.Normal → (∀ g ∈ N, (g.val.val-1)^n = 0) → N = ⊥) ∧
  (∀ a : Lattice r, ∃ e : Fin n → ℤ, ∀ j, a j = ∑ i, e i * w i j) ∧
  (∀ t : Fin r → kˣ, ∃ g ∈ G, g.val = tor w t) ∧
  (∀ g ∈ G, (∀ t : Fin r → kˣ, Commute g.val (tor w t)) → ∃ t, g.val = tor w t) ∧
  (∀ a b : Lattice r, (a,b) ∈ D ↔ root G w a ∧ pairing a b = 2 ∧
    ∃ g ∈ G, ∀ t : Fin r → kˣ, g.val * tor w t * g.inv =
      tor w (fun i => t i / chi t a ^ b i))

def mats (G : Subgroup (M k n)ˣ) : Set (M k n) := {x | ∃ g ∈ G, g.val = x}

variable {G : Subgroup (M k n)ˣ} {w : Fin n → Lattice r}
  {D : Finset (Lattice r × Lattice r)}

theorem mats_mem {x : (M k n)ˣ} (hx : x ∈ G) : x.val ∈ mats G := ⟨x,hx,rfl⟩

theorem group (G : Subgroup (M k n)ˣ) : GroupData (mats G) := by
  refine ⟨mats_mem G.one_mem, ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨x.isUnit, ?_, ?_⟩
  · rw [← Matrix.coe_units_inv]
    exact mats_mem (G.inv_mem hx)
  · rintro _ ⟨y,hy,rfl⟩
    exact mats_mem (G.mul_mem hx hy)

theorem model.irreducible (h : model G w D) : irred (mats G) := by
  let f : IX n → Bi n := fun i => (true,i)
  have hv (p : P k n) : vanish G (MvPolynomial.rename f p) ↔ zero (mats G) p := by
    constructor
    · rintro he _ ⟨x,hx,rfl⟩
      have hz := he x hx
      rw [MvPolynomial.eval_rename] at hz
      exact hz
    · intro he x hx
      rw [MvPolynomial.eval_rename]
      exact he _ (mats_mem hx)
  intro p q hp
  rw [← hv, map_mul] at hp
  rw [← hv, ← hv]
  exact h.1 _ _ hp

theorem rat_both (i : Bi n) : rational (fun z : M k n => coord z z⁻¹ i) := by
  rcases i with ⟨_|_, i, j⟩
  · exact rat_inv i j
  · exact rat_entry i j

theorem rat_eval (p : MvPolynomial (Bi n) k) :
    rational (fun z : M k n => MvPolynomial.eval (coord z z⁻¹) p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.eval_C]
    exact rat_const _
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (rat_both _)

theorem model.isClosed (h : model G w D) : WG.closed (mats G) := by
  intro x hx hpt
  refine ⟨hx.unit,h.2.1 _ ?_,rfl⟩
  intro p hp
  obtain ⟨m,q,hq⟩ := rat_eval p
  have hz : zero (mats G) q := by
    rintro _ ⟨y,hy,rfl⟩
    rw [← ev_self, hq y.val ((group G).det (mats_mem hy))]
    change y.val.det ^ m * MvPolynomial.eval (coord y.val y.val⁻¹) p = 0
    rw [Matrix.inv_eq_right_inv y.val_inv]
    exact (congrArg (fun c : k => y.val.det ^ m * c) (hp y hy)).trans (mul_zero _)
  have he := hpt _ hz
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hx
  rw [hq x hd] at he
  have hem := (hd.pow m).mul_right_eq_zero.mp he
  change MvPolynomial.eval (coord hx.unit.val hx.unit.val⁻¹) p = 0 at hem
  rw [Matrix.inv_eq_right_inv hx.unit.val_inv] at hem
  exact hem

theorem model.reductive (h : model G w D) : Reductive (mats G) := by
  intro N hN x hx
  let A : Subgroup G :=
    { carrier := {a | a.val.val ∈ N}
      one_mem' := N.one_mem
      mul_mem' := fun ha hb => N.mul_mem ha hb
      inv_mem' := by
        intro a ha
        change a.val.val ∈ N at ha
        change (a.val⁻¹).val ∈ N
        rw [Matrix.coe_units_inv]
        exact (hN _ ha).2.1 }
  have hn : A.Normal := by
    constructor
    intro a ha b
    change b.val.val * a.val.val * (b.val⁻¹).val ∈ N
    rw [Matrix.coe_units_inv]
    exact (hN _ ha).2.2.2 _ (mats_mem b.property)
  have hb := h.2.2.1 A hn (fun a ha => (hN _ ha).2.2.1)
  obtain ⟨g,hg,rfl⟩ := (hN x hx).1
  have eq := (Subgroup.eq_bot_iff_forall A).mp hb ⟨g,hg⟩ hx
  exact congrArg (fun z : G => z.val.val) eq

end SatakeData
end
end

section
noncomputable section
namespace SatakeData
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WC
variable {k : Type} [Field k] {n r : ℕ}
  {G : Subgroup (M k n)ˣ} {w : Fin n → Lattice r}
  {D : Finset (Lattice r × Lattice r)}

def grade (w : Fin n → Lattice r) (a : Lattice r) : Fin n → ℤ :=
  fun i => pairing (w i) a

lemma chi_pow (c : kˣ) (a b : Lattice r) :
    chi (fun j => c ^ b j) a = c ^ pairing a b := by
  have h (s : Finset (Fin r)) :
      ∏ j ∈ s, (c ^ b j) ^ a j = c ^ (∑ j ∈ s, a j * b j) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, zpow_add, ih, mul_comm (a i), zpow_mul]
  exact h _

lemma tor_pow (w : Fin n → Lattice r) (c : kˣ) (a : Lattice r) :
    tor w (fun j => c ^ a j) = pt (grade w a) c := by
  simp only [tor, pt, grade, chi_pow]

lemma model.grade_co (h : model G w D) (a : Lattice r) :
    co (mats G) (grade w a) := by
  intro c
  rw [← tor_pow]
  exact h.2.2.2.2.1 _

lemma model.coord_co (h : model G w D) (j : Fin r) :
    co (mats G) (fun i => w i j) := by
  have he : grade w (Pi.single j 1) = fun i => w i j := by
    funext i
    simp [grade, pairing, Pi.single_apply]
  rw [← he]
  exact h.grade_co _

lemma tor_diag (w : Fin n → Lattice r) (t : Fin r → kˣ) : diag (tor w t) :=
  fun _ _ hij => Matrix.diagonal_apply_ne _ hij

lemma comm_diag {x y : M k n} (hx : diag x) (hy : diag y) : Commute x y := by
  change x*y = y*x
  rw [diag_eq hx, diag_eq hy, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  exact congrArg Matrix.diagonal (funext fun _ => mul_comm _ _)

lemma model.diag_of_comm (h : model G w D) {g : M k n} (hg : g ∈ mats G)
    (hc : ∀ t : Fin r → kˣ, Commute g (tor w t)) : ∃ t, g = tor w t := by
  obtain ⟨x,hx,rfl⟩ := hg
  exact h.2.2.2.2.2.1 x hx hc

lemma model.param (h : model G w D) : torusParam (mats G) := by
  intro x hx
  obtain ⟨t,rfl⟩ := h.diag_of_comm hx.1 (fun t => comm_diag hx.2 (tor_diag w t))
  refine ⟨r,t,fun j i => w i j,h.coord_co,fun i => ?_⟩
  rw [tor, Matrix.diagonal_apply_eq]
  exact map_prod (Units.coeHom k) (fun j => t j ^ w i j) Finset.univ

lemma model.maximal (h : model G w D) : maxT (mats G) := by
  intro x hx hc
  obtain ⟨t,ht⟩ := h.diag_of_comm hx (fun t => hc _
    ⟨h.2.2.2.2.1 t,tor_diag w t⟩)
  exact ⟨hx, ht.symm ▸ tor_diag w t⟩

theorem model.rank [IsAlgClosed k] (h : model G w D) : RankOne (mats G) :=
  rank_one_of_reductive (group _) h.irreducible h.isClosed h.reductive h.param h.maximal

theorem model.decomposition [IsAlgClosed k] (h : model G w D) (a : Lattice r) :
    WN.Bruhat (mats G) (grade w a) :=
  bruhat (group _) h.irreducible h.isClosed h.param h.maximal h.rank _ (h.grade_co _)

end SatakeData
end
end

section
noncomputable section
namespace SatakeData
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WC
variable {k : Type} [Field k] {n r : ℕ} {G : Subgroup (M k n)ˣ}
    {w : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}

lemma zpow_sum (c : kˣ) {ι : Type} (f : ι → ℤ) (s : Finset ι) :
    c ^ (∑ j ∈ s, f j) = ∏ j ∈ s, c ^ f j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, zpow_add, ih]

lemma chi_combo (z : Fin r → kˣ) (w : Fin n → Lattice r) (c : Fin n → ℤ) :
    chi z (fun j => ∑ i, c i * w i j) = ∏ i, chi z (w i) ^ c i := by
  simp only [chi,zpow_sum,← Finset.prod_zpow]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  rw [mul_comm, zpow_mul]

lemma model.coordinates (h : model G w D) (v : Fin n → ℤ) (hv : co (mats G) v) [Infinite k] :
    ∃ b : Lattice r, grade w b = v := by
  choose c hc using (fun j : Fin r => h.2.2.2.1 (Pi.single j 1))
  let b : Lattice r := fun j => ∑ i, v i * c j i
  refine ⟨b,?_⟩
  funext i
  apply zpow_eq_ext (k := k)
  intro z
  obtain ⟨t,ht⟩ := h.diag_of_comm (hv z) (fun t => comm_diag (pt_diag v z) (tor_diag w t))
  have he (i : Fin n) : chi t (w i) = z ^ v i := by
    apply Units.ext
    have hem := congrArg (fun m : M k n => m i i) ht.symm
    simpa only [tor,pt,Matrix.diagonal_apply_eq] using hem
  have hc' (j : Fin r) : chi t (Pi.single j 1) = z ^ b j := by
    rw [show (Pi.single j 1 : Lattice r) = _ from funext (hc j),chi_combo]
    simp only [he,b,zpow_sum,zpow_mul]
  have hz : (fun j => z ^ b j) = t := by
    funext j
    rw [← hc']
    simp [chi,Pi.single_apply]
  have hh := tor_pow w z b
  rw [hz,← ht] at hh
  have hm := congrArg (fun m : M k n => m i i) hh.symm
  simpa only [pt, Matrix.diagonal_apply_eq] using hm

lemma model.chi_inj (h : model G w D) {t t' : Fin r → kˣ}
    (e : tor w t = tor w t') : t = t' := by
  have he (i : Fin n) : chi t (w i) = chi t' (w i) := by
    apply Units.ext
    have hem := congrArg (fun m : M k n => m i i) e
    simpa only [tor,Matrix.diagonal_apply_eq] using hem
  funext j
  obtain ⟨c,hc⟩ := h.2.2.2.1 (Pi.single j 1)
  have eq : chi t (Pi.single j 1) = chi t' (Pi.single j 1) := by
    rw [show (Pi.single j 1 : Lattice r) = _ from funext hc,chi_combo,chi_combo]
    simp only [he]
  simpa [chi,Pi.single_apply] using eq

end SatakeData
end
end

section
noncomputable section
namespace SatakeData
open LiuWeyl LiuWeyl.WG LiuWeyl.WY

variable {k : Type} [Field k] {n r : ℕ} {G : Subgroup (M k n)ˣ}
    {w : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}

/-- The integral height on the dual lattice associated to the given weights. -/
def dualHeight (w : Fin n → Lattice r) (h : Lattice r) : Lattice r :=
  fun j => ∑ i, pairing (w i) h * w i j

lemma pairing_combo (w : Fin n → Lattice r) (c : Fin n → ℤ) (b : Lattice r) :
    pairing (fun j => ∑ i, c i * w i j) b = ∑ i, c i * pairing (w i) b := by
  simp only [pairing, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

lemma pairing_dualHeight (w : Fin n → Lattice r) (h b : Lattice r) :
    pairing b (dualHeight w h) = ∑ i, pairing (w i) h * pairing (w i) b := by
  have symm : pairing b (dualHeight w h) = pairing (dualHeight w h) b :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  exact symm.trans (pairing_combo w (fun i => pairing (w i) h) b)

lemma grade_dualHeight (w u : Fin n → Lattice r) (h : Lattice r)
    (σ τ : Equiv.Perm (Fin n))
    (hp : ∀ i j, pairing (w (σ i)) (u (τ j)) = pairing (w i) (u j))
    (hf : ∀ i, grade w h (σ i) = grade w h i) :
    ∀ j, grade u (dualHeight w h) (τ j) = grade u (dualHeight w h) j := by
  intro j
  unfold grade at hf ⊢
  rw [pairing_dualHeight, pairing_dualHeight,
    ← Equiv.sum_comp σ (fun i => pairing (w i) h * pairing (w i) (u (τ j)))]
  exact Finset.sum_congr rfl fun i _ => congrArg₂ (· * ·) (hf i) (hp i j)

lemma model.gram_square_pos (hG : model G w D) {d : Lattice r × Lattice r} (hd : d ∈ D) :
    0 < ∑ i, pairing (w i) d.2 ^ 2 := by
  have hp := ((hG.2.2.2.2.2.2 d.1 d.2).mp hd).2.1
  have ex : ∃ i, pairing (w i) d.2 ≠ 0 := by
    by_contra! hz
    obtain ⟨c,hc⟩ := hG.2.2.2.1 d.1
    have eq : d.1 = fun j => ∑ i, c i * w i j := funext hc
    rw [eq, pairing_combo] at hp
    simp [hz] at hp
  obtain ⟨i,hi⟩ := ex
  exact Finset.sum_pos' (fun j _ => sq_nonneg _)
    ⟨i,Finset.mem_univ i,sq_pos_of_ne_zero hi⟩

variable [Infinite k]

/-- Evaluate the conjugation in the root datum at a one-parameter subgroup.
A nonzero term of the determinant pairs the weight spaces with multiplicities. -/
lemma model.gram_perm (hG : model G w D) {d : Lattice r × Lattice r} (hd : d ∈ D) :
    ∃ ρ : Equiv.Perm (Fin n), ∀ i (x : Lattice r),
      pairing (w (ρ i)) x = pairing (w i) x - pairing (w i) d.2 * pairing d.1 x := by
  obtain ⟨g,hg,he⟩ := ((hG.2.2.2.2.2.2 d.1 d.2).mp hd).2.2
  obtain ⟨ρ,hρ⟩ := WY.nz_perm g.val ((group G).det (mats_mem hg))
  refine ⟨ρ,?_⟩
  intro i x
  apply zpow_eq_ext (k := k)
  intro c
  let t : Fin r → kˣ := fun j => c ^ x j
  let t' : Fin r → kˣ := fun j => t j / chi t d.1 ^ d.2 j
  have hm : g.val * tor w t = tor w t' * g.val := by
    rw [show tor w t' = _ from (he t).symm,Matrix.mul_assoc,g.inv_val,mul_one]
  have hχ : chi t (w (ρ i)) = chi t' (w i) := by
    apply Units.ext
    have h0 := congrArg (fun m : M k n => m i (ρ i)) hm
    change (g.val * tor w t) i (ρ i) = (tor w t' * g.val) i (ρ i) at h0
    rw [tor,tor,Matrix.mul_diagonal,Matrix.diagonal_mul,mul_comm (g.val i (ρ i))] at h0
    exact mul_right_cancel₀ (hρ i) h0
  have trans : chi t' (w i) = chi t (w i) / chi t d.1 ^ pairing (w i) d.2 := by
    rw [← chi_pow, chi, chi]
    simp only [t', div_zpow, Finset.prod_div_distrib, chi]
  rw [trans] at hχ
  simp only [t, chi_pow] at hχ
  rw [← zpow_mul, div_eq_mul_inv, ← zpow_sub, mul_comm (pairing d.1 x)] at hχ
  exact congrArg (fun z : kˣ => z.val) hχ

/-- The root and coroot heights are proportional with positive factor. -/
theorem model.gram_identity (hG : model G w D) (h : Lattice r)
    {d : Lattice r × Lattice r} (hd : d ∈ D) :
    2 * pairing d.2 (dualHeight w h) =
      (∑ i, pairing (w i) d.2 ^ 2) * pairing d.1 h := by
  obtain ⟨ρ,hρ⟩ := hG.gram_perm hd
  have hp := ((hG.2.2.2.2.2.2 d.1 d.2).mp hd).2.1
  let f := fun i => pairing (w i) h * pairing (w i) d.2
  have ht : (∑ i, f i) + (∑ i, f (ρ i)) =
      (∑ i, pairing (w i) d.2 ^ 2) * pairing d.1 h := by
    rw [← Finset.sum_add_distrib, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    simp only [f,hρ,hp]
    ring
  rw [Equiv.sum_comp ρ f] at ht
  rw [pairing_dualHeight,two_mul]
  exact ht

theorem model.gram_pos (hG : model G w D) (h : Lattice r)
    {d : Lattice r × Lattice r} (hd : d ∈ D) :
    0 < pairing d.2 (dualHeight w h) ↔ 0 < pairing d.1 h := by
  have he := hG.gram_identity h hd
  have hp := hG.gram_square_pos hd
  constructor
  · intro hn
    by_contra! hle
    have := mul_nonpos_of_nonneg_of_nonpos hp.le hle
    omega
  · intro hn
    have := mul_pos hp hn
    omega

theorem model.gram_regular (hG : model G w D) (h : Lattice r)
    (hreg : ∀ d ∈ D, pairing d.1 h ≠ 0) :
    ∀ d ∈ D, pairing d.2 (dualHeight w h) ≠ 0 := by
  intro d hd hz
  have he := hG.gram_identity h hd
  rw [hz,mul_zero] at he
  exact mul_ne_zero (hG.gram_square_pos hd).ne' (hreg d hd) he.symm

theorem model.gram_regular_swap (hG : model G w D) (h : Lattice r)
    (hreg : ∀ d ∈ D, pairing d.1 h ≠ 0) :
    ∀ d ∈ D.image Prod.swap, pairing d.1 (dualHeight w h) ≠ 0 := by
  intro d hd
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hd
  exact hG.gram_regular h hreg e he

end SatakeData
end
end

section
noncomputable section
namespace SatakeData
open LiuWeyl LiuWeyl.WG LiuWeyl.WY

variable {k l : Type} [Field k] [Field l] {n r : ℕ} {G : Subgroup (M k n)ˣ}
    {L : Subgroup (M l n)ˣ} {w u : Fin n → Lattice r}
    {D : Finset (Lattice r × Lattice r)}

abbrev ModelW (G : Subgroup (M k n)ˣ) := ↥(WY.WG (group G))

def reflectParam (a b : Lattice r) (t : Fin r → kˣ) : Fin r → kˣ :=
  fun j => t j / chi t a ^ b j

lemma chi_reflect (a b y : Lattice r) (t : Fin r → kˣ) :
    chi (reflectParam a b t) y = chi t y / chi t a ^ pairing y b := by
  rw [← chi_pow,chi,chi]
  simp only [reflectParam,div_zpow,Finset.prod_div_distrib,chi]

lemma reflectParam_twice {a b : Lattice r} (hab : pairing a b = 2) (t : Fin r → kˣ) :
    reflectParam a b (reflectParam a b t) = t := by
  have he : chi (reflectParam a b t) a = (chi t a)⁻¹ := by
    rw [chi_reflect,hab,show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl,zpow_natCast,pow_two]
    rw [div_eq_iff_eq_mul,← mul_assoc,inv_mul_cancel,one_mul]
  funext j
  change (t j / chi t a ^ b j) / chi (reflectParam a b t) a ^ b j = t j
  rw [he,inv_zpow,div_eq_mul_inv,div_eq_mul_inv,inv_inv,mul_assoc,inv_mul_cancel,mul_one]

lemma model.reflect_normal (h : model G w D) {a b : Lattice r} (hab : pairing a b = 2)
    {g : (M k n)ˣ} (hg : g ∈ G)
    (he : ∀ t : Fin r → kˣ, g.val * tor w t * g.inv = tor w (reflectParam a b t)) :
    normal (mats G) g.val := by
  have ht (t : Fin r → kˣ) : T (mats G) (tor w t) :=
    ⟨h.2.2.2.2.1 t,tor_diag w t⟩
  have param (z) (hz : T (mats G) z) : ∃ t, z = tor w t :=
    h.diag_of_comm hz.1 fun t => comm_diag hz.2 (tor_diag w t)
  refine ⟨mats_mem hg,?_,?_⟩
  · intro z hz
    obtain ⟨t,rfl⟩ := param z hz
    rw [Matrix.inv_eq_right_inv g.val_inv,he]
    exact ht _
  · intro z hz
    obtain ⟨t,rfl⟩ := param z hz
    have back : g.val * tor w (reflectParam a b t) * g.inv = tor w t := by
      rw [he,reflectParam_twice hab]
    rw [Matrix.inv_eq_right_inv g.val_inv, ← back, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      g.inv_val,one_mul,Matrix.mul_assoc,g.inv_val,mul_one]
    exact ht _

def Reflects (w : Fin n → Lattice r) (ρ : ModelW G) (a b : Lattice r) : Prop :=
  ∀ i x, pairing (w (WY.coord ρ i)) x = pairing (w i) x - pairing (w i) b * pairing a x

def Aligned (w u : Fin n → Lattice r) (γ : ModelW G) (σ : ModelW L) : Prop :=
  ∀ i j, pairing (w (WY.coord γ i)) (u (WY.coord σ j)) = pairing (w i) (u j)

lemma pair_flip (a b : Lattice r) : pairing a b = pairing b a :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma align_reflect {γ : ModelW G} {σ : ModelW L} {a b : Lattice r}
    (hab : pairing a b = 2) (hγ : Reflects w γ a b) (hσ : Reflects u σ b a) :
    Aligned w u γ σ := by
  intro i j
  rw [hγ, pair_flip (w i) (u (WY.coord σ j)),hσ,
    pair_flip a (u (WY.coord σ j)),hσ,
    pair_flip (u j) (w i),pair_flip (u j) a,pair_flip b (w i),pair_flip b a,hab]
  ring

variable [Infinite k]

lemma model.weyl_reflect (h : model G w D) {d : Lattice r × Lattice r} (hd : d ∈ D) :
    ∃ ρ : ModelW G, Reflects w ρ d.1 d.2 := by
  obtain ⟨_,hp,g,hg,he⟩ := (h.2.2.2.2.2.2 d.1 d.2).mp hd
  change ∀ t : Fin r → kˣ, g.val * tor w t * g.inv = tor w (reflectParam d.1 d.2 t) at he
  let y : WY.Norm (mats G) := ⟨g.val,h.reflect_normal hp hg he⟩
  let ρ : ModelW G := ⟨onT (group G) y,y,rfl⟩
  refine ⟨ρ,?_⟩
  intro i x
  apply zpow_eq_ext (k := k)
  intro c
  let t : Fin r → kˣ := fun j => c ^ x j
  let z : Torus (mats G) := ⟨tor w t,h.2.2.2.2.1 t,tor_diag w t⟩
  have e := (WY.coord_spec ρ z i).symm
  change (tor w t) (WY.coord ρ i) (WY.coord ρ i) =
    (g.val * tor w t * g.val⁻¹) i i at e
  rw [Matrix.inv_eq_right_inv g.val_inv,he,tor,tor,Matrix.diagonal_apply_eq,
    Matrix.diagonal_apply_eq,chi_reflect] at e
  simp only [t,chi_pow] at e
  rw [← zpow_mul,div_eq_mul_inv,← zpow_sub,mul_comm (pairing d.1 x)] at e
  exact e

lemma model.coord_one (h : model G w D) (i : Fin n) :
    w (WY.coord (1 : ModelW G) i) = w i := by
  funext j
  let x : Co (mats G) := ⟨fun i => w i j,h.coord_co j⟩
  exact congrArg (fun y : Co (mats G) => y.val i) (act_one (h := group G) x)

lemma model.coord_mul (h : model G w D) (γ δ : ModelW G) (i : Fin n) :
    w (WY.coord (γ * δ) i) = w (WY.coord δ (WY.coord γ i)) := by
  funext j
  let x : Co (mats G) := ⟨fun i => w i j,h.coord_co j⟩
  exact congrArg (fun y : Co (mats G) => y.val i) (act_mul γ δ x)

lemma model.coord_entry (h : model G w D) (x : WY.Norm (mats G))
    (γ : ModelW G) (hx : onT (group G) x = γ.val) {i a : Fin n} (ha : x.val i a ≠ 0) :
    w (WY.coord γ i) = w a := by
  funext j
  apply zpow_eq_ext (k := k)
  intro c
  let v : Co (mats G) := ⟨fun i => w i j,h.coord_co j⟩
  have e := WY.normal_entry (group G) x (coPt v c) ha
  rw [hx,WY.coord_spec] at e
  simpa only [coPt,pt,v,Matrix.diagonal_apply_eq] using e

variable [Infinite l]

lemma aligned_one (h : model G w D) (h' : model L u (D.image Prod.swap)) :
    Aligned w u (1 : ModelW G) (1 : ModelW L) := by
  intro i j
  rw [h.coord_one,h'.coord_one]

lemma Aligned.mul (h : model G w D) (h' : model L u (D.image Prod.swap))
    {γ δ : ModelW G} {σ τ : ModelW L}
    (h₁ : Aligned w u γ σ) (h₂ : Aligned w u δ τ) :
    Aligned w u (γ * δ) (σ * τ) := by
  intro i j
  rw [h.coord_mul,h'.coord_mul,h₂,h₁]

end SatakeData
end
end

section
noncomputable section
namespace SatakeData.WeylStep
open LiuWeyl LiuWeyl.WG LiuWeyl.WY

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {h : GroupData G}

abbrev CW (h : GroupData G) := ↥(coSubmodule h)

def dot (x : CW h) : CW h →ₗ[ℤ] ℤ where
  toFun y := pairing x.val y.val
  map_add' y z := by
    change (∑ i, x.val i * (y.val i + z.val i)) = _ + _
    simp only [mul_add, Finset.sum_add_distrib, pairing]
  map_smul' a y := by
    change (∑ i, x.val i * (a * y.val i)) = a * ∑ i, x.val i * y.val i
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma dot_comm (x y : CW h) : dot x y = dot y x := by
  change (∑ i, x.val i * y.val i) = ∑ i, y.val i * x.val i
  exact Finset.sum_congr rfl fun i _ => mul_comm (x.val i) (y.val i)

lemma dot_pos {x : CW h} (hx : x ≠ 0) : 0 < dot x x := by
  have hex : ∃ i, x.val i ≠ 0 := by
    by_contra! he
    exact hx (Subtype.ext (funext he))
  obtain ⟨i,hi⟩ := hex
  change 0 < ∑ i, x.val i * x.val i
  simp only [← sq]
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨i,Finset.mem_univ i,sq_pos_of_ne_zero hi⟩

lemma dot_iso (σ : ↥(WY.WG h)) (x y : CW h) :
    dot (actLinear σ x) (actLinear σ y) = dot x y :=
  Equiv.sum_comp (WY.coord σ) (fun i => x.val i * y.val i)

lemma dot_reflection (ρ : ↥(WY.WG h)) (f : CW h →ₗ[ℤ] ℤ) (b : CW h)
    (hb : f b = 2) (hr : ∀ x, actLinear ρ x = x - f x • b) (x : CW h) :
    2 * dot x b = f x * dot b b := by
  have hneg : actLinear ρ b = -b := by
    rw [hr,hb,two_smul]
    abel
  have he := dot_iso ρ x b
  rw [hneg,hr,map_neg,dot_comm _ b,map_sub,map_smul,smul_eq_mul,dot_comm b x] at he
  omega

/-- The orbit sum of a vector perpendicular to the fixed module vanishes. -/
lemma orbit_zero (σ : ↥(WY.WG h)) {m : ℕ} (hm : actLinear σ ^ m = 1)
    (b : CW h) (hp : ∀ x, actLinear σ x = x → dot x b = 0) :
    (∑ i ∈ Finset.range m, actLinear σ ^ i) b = 0 := by
  let A := actLinear σ
  let W := (∑ i ∈ Finset.range m, A ^ i) b
  have hw : A W = W := WY.Cycle.fixed_sum hm b
  have hz (i : ℕ) : dot W ((A ^ i) b) = 0 := by
    induction i with
    | zero => rw [pow_zero,one_apply_eq_self]; exact hp W hw
    | succ i ih =>
      rw [pow_succ',mul_apply_eq_comp]
      have e := dot_iso σ W ((A^i) b)
      change dot (A W) (A ((A^i) b)) = _ at e
      rw [hw] at e
      exact e.trans ih
  have he : dot W W = 0 := by
    change dot W ((∑ i ∈ Finset.range m, A ^ i) b) = 0
    rw [LinearMap.sum_apply,map_sum]
    exact Finset.sum_eq_zero fun i _ => hz i
  exact Classical.byContradiction fun hn => (dot_pos (show W ≠ 0 from hn)).ne' he

lemma orbit_difference {V : Type} [AddCommGroup V] (A : Module.End ℤ V)
    (b : V) (m : ℕ) (hz : (∑ i ∈ Finset.range m, A ^ i) b = 0) :
    ∃ y : V, A y = y - (m : ℤ) • b := by
  let B := ∑ j ∈ Finset.range m, ∑ i ∈ Finset.range j, A ^ i
  have he : (A-1) * B = (∑ i ∈ Finset.range m, A ^ i) - m • (1 : Module.End ℤ V) := by
    unfold B
    rw [Finset.mul_sum]
    simp only [mul_geom_sum,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range]
  have e := DFunLike.congr_fun he b
  rw [mul_apply_eq_comp,LinearMap.sub_apply,one_apply_eq_self,LinearMap.sub_apply,hz,
    LinearMap.smul_apply,one_apply_eq_self,zero_sub] at e
  refine ⟨B b,?_⟩
  rw [show (m : ℤ) • b = m • b by simp]
  exact (sub_eq_iff_eq_add.mp e).trans (by abel)

lemma dot_shift (y b : CW h) (m : ℤ) :
    dot (y - m • b) (y - m • b) = dot y y - m * (2 * dot y b) + m * m * dot b b := by
  rw [map_sub,map_smul,smul_eq_mul,dot_comm _ y,map_sub,map_smul,smul_eq_mul,
    dot_comm (y - m • b) b,map_sub,map_smul,smul_eq_mul,dot_comm b y]
  ring

/-- A reflection whose hyperplane contains the fixed module enlarges it
strictly after left multiplication. All witnesses remain integral. -/
theorem strict [Infinite k] (σ ρ : ↥(WY.WG h)) (f : CW h →ₗ[ℤ] ℤ) (b : CW h)
    (hb : f b = 2) (hr : ∀ x, actLinear ρ x = x - f x • b)
    (hf : ∀ x, actLinear σ x = x → f x = 0) :
    (∀ x, actLinear σ x = x → actLinear (ρ * σ) x = x) ∧
      ∃ y, actLinear (ρ * σ) y = y ∧ f y ≠ 0 := by
  have comp (x : CW h) : actLinear (ρ * σ) x = actLinear ρ (actLinear σ x) :=
    act_mul ρ σ x
  refine ⟨fun x hx => by rw [comp,hx,hr,hf x hx,zero_smul,sub_zero],?_⟩
  haveI := wg_finite h
  let m := orderOf σ
  have hm : actLinear σ ^ m = 1 := (WY.Cycle.pow_period σ (pow_orderOf_eq_one σ)).1
  have hm' : (m : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr (orderOf_pos σ).ne'
  have hdot := dot_reflection ρ f b hb hr
  have hz := orbit_zero σ hm b (fun x hx => by
    have eq := hdot x
    rw [hf x hx,zero_mul] at eq
    omega)
  obtain ⟨y,hy⟩ := orbit_difference (actLinear σ) b m hz
  have hne : b ≠ 0 := by
    rintro rfl
    rw [map_zero] at hb
    omega
  have he := (dot_iso σ y y).symm
  rw [hy,dot_shift,hdot] at he
  have ht : (m : ℤ) * dot b b * (f y - (m : ℤ)) = 0 := by linear_combination he
  have hfy := sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left
    (mul_ne_zero hm' (dot_pos hne).ne'))
  refine ⟨y,?_,hfy.symm ▸ hm'⟩
  rw [comp,hy,hr,map_sub,map_smul,smul_eq_mul,hfy,hb,
    show (m : ℤ) - m * 2 = -(m : ℤ) by ring,neg_smul]
  abel

end SatakeData.WeylStep
end
end

section
noncomputable section
namespace SatakeData
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WC
variable {k : Type} [Field k] {n r : ℕ} {G : Subgroup (M k n)ˣ}
    {w : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}

def twoEval {B : Type} [CommRing B] [Algebra k B] (x : M B n) :
    MvPolynomial (Bi n) k →ₐ[k] B :=
  MvPolynomial.aeval fun j => if j.1 then x j.2.1 j.2.2 else x⁻¹ j.2.1 j.2.2

lemma clear_variable (i : Bi n) :
    ∃ (d : ℕ) (q : P k n), ∀ (B : Type) [CommRing B] [Algebra k B] (x : M B n),
    IsUnit x.det → ev x q = x.det^d * twoEval (k := k) x (MvPolynomial.X i) := by
  rcases i with ⟨_|_,j⟩
  · obtain ⟨d,q,hq⟩ := clear_inv (MvPolynomial.X j : P k n)
    refine ⟨d,q,?_⟩
    intro B _ _ x hx
    rw [hq _ x hx]
    simp only [ev, twoEval, MvPolynomial.aeval_X, coords] <;> rfl
  · refine ⟨0, MvPolynomial.X j, ?_⟩
    intro B _ _ x hx
    simp only [pow_zero, one_mul, ev, twoEval, MvPolynomial.aeval_X, coords] <;> rfl

lemma clear_both (f : MvPolynomial (Bi n) k) :
    ∃ (d : ℕ) (q : P k n), ∀ (B : Type) [CommRing B] [Algebra k B] (x : M B n),
    IsUnit x.det → ev x q = x.det^d * twoEval x f := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0,MvPolynomial.C c,?_⟩
    intro B _ _ x hx
    simp only [ev, twoEval, MvPolynomial.aeval_C, pow_zero, one_mul]
  | add f g hf hg =>
    obtain ⟨a,p,hp⟩ := hf
    obtain ⟨b,q,hq⟩ := hg
    refine ⟨a+b,detPoly k n ^ b * p + detPoly k n ^ a * q,?_⟩
    intro B _ _ x hx
    rw [map_add, map_mul, map_mul, map_pow, map_pow, ev_detPoly, hp _ x hx, hq _ x hx,
        map_add, pow_add]
    ring
  | mul_X f i hf =>
    obtain ⟨a,p,hp⟩ := hf
    obtain ⟨b,q,hq⟩ := clear_variable (k := k) i
    refine ⟨a+b,p*q,?_⟩
    intro B _ _ x hx
    rw [map_mul, hp _ x hx, hq _ x hx, map_mul, pow_add, mul_mul_mul_comm]

lemma two_point {B : Type} [CommRing B] [Algebra k B] {x : M B n} (h : point (mats G) x)
    (hu : IsUnit x) (f : MvPolynomial (Bi n) k) (hf : vanish G f) : twoEval x f = 0 := by
  obtain ⟨d,q,hq⟩ := clear_both f
  have h0 : zero (mats G) q := by
    rintro _ ⟨y,hy,rfl⟩
    rw [← ev_self, hq _ y.val ((group G).det (mats_mem hy)), twoEval,
      MvPolynomial.aeval_eq_eval, Matrix.inv_eq_right_inv y.val_inv]
    exact (congrArg (fun c : k => y.val.det ^ d * c) (hf y hy)).trans (mul_zero _)
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have he := h q h0
  rw [hq _ x hd] at he
  exact (hd.pow d).mul_right_eq_zero.mp he

lemma pin_of_lie {a : Lattice r} {x : M k n}
    (hx : lie (mats G) x) (hne : x ≠ 0) (hw : ∀ i j, x i j ≠ 0 → w i - w j = a) :
    pin G w a x := by
  refine ⟨hne,hw,?_⟩
  intro f hf
  let c := fun j : Bi n => Polynomial.C (coord (1 : M k n) 1 j) +
    Polynomial.X * Polynomial.C (coord x (-x) j)
  have he : (jet k 2).comp (MvPolynomial.aeval c) = twoEval (firstJet x) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨_|_,i,j⟩ <;>
      simp only [AlgHom.comp_apply, twoEval, MvPolynomial.aeval_X, firstJet_inverse,
        c, coord, Bool.false_eq_true, ↓reduceIte] <;>
      simp only [firstJet, line, Matrix.map_apply,
        Matrix.of_apply, mul_comm Polynomial.X]
  have hz := two_point ((lie_jet (group _).one x).mp hx) (firstJet_unit x) f hf
  rw [← he, AlgHom.comp_apply, jet_zero, Polynomial.X_pow_dvd_iff] at hz
  exact hz 1 (by decide)

end SatakeData
end
end

section
noncomputable section
namespace SatakeData
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WC
variable {k : Type} [Field k] [IsAlgClosed k] {n r : ℕ} {G : Subgroup (M k n)ˣ}
    {w : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}
    {i j : Fin n} {x : M k n}

/-- The integral coordinates furnished by LiuWeyl's rank-one factorization
also describe conjugation on the given torus, including in characteristic two. -/
lemma reflection_vec (R : RankLine (mats G) x i j) :
    ∃ v : Fin n → ℤ, co (mats G) v ∧ v i - v j = 2 ∧
      ∀ a, R.w a - R.wr a = (R.w i - R.w j) * v a := by
  obtain ⟨b,q,hu,hh,he⟩ := R.factor
  choose v hv _ using R.coroot_coord hu hh he
  have hc : co (mats G) v := by
    apply co_sat R.group R.d_pos.ne'
    have eq : WG.wt i j R.w • v = R.w + -R.wr := by
      ext a
      rw [Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.neg_apply,← sub_eq_add_neg,← hv]
    rw [eq]
    exact R.group.co_add R.cw (R.group.co_neg R.cwr)
  refine ⟨v,hc,?_,hv⟩
  apply mul_left_cancel₀ R.d_pos.ne'
  rw [mul_sub,← hv,← hv]
  have e := R.wr_diff
  rw [WG.wt]
  omega

lemma reflect_entry (R : RankLine (mats G) x i j) (v : Fin n → ℤ)
    (hv : ∀ a, R.w a - R.wr a = (R.w i - R.w j) * v a)
    {a b : Fin n} (hab : R.z⁻¹ a b ≠ 0) (f : Fin n → ℤ) (hf : co (mats G) f) :
    f a - f b = v a * (f i - f j) := by
  have he : R.wr a = R.w b := by
    apply zpow_eq_ext (k := k)
    intro c
    have h0 := congrArg (fun m : M k n => m a b) (R.rev_comm_inv ⟨R.w,R.cw⟩ c).symm
    change (pt R.wr c * R.z⁻¹) a b = (R.z⁻¹ * pt R.w c) a b at h0
    rw [pt,pt,Matrix.diagonal_mul,Matrix.mul_diagonal,mul_comm (R.z⁻¹ a b)] at h0
    exact mul_right_cancel₀ hab h0
  let d := R.w i - R.w j
  let u := d • f + -((f i - f j) • R.w)
  have hu : co (mats G) u :=
    R.group.co_add (R.group.co_zsmul _ hf) (R.group.co_neg (R.group.co_zsmul _ R.cw))
  have hu' : u i = u j := by
    simp only [u,d,Pi.add_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have he' : u a = u b := by
    by_contra hn
    exact hab (R.zi_fix u ⟨hu,hu'⟩ a b hn)
  simp only [u,Pi.add_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul] at he'
  have hva : R.w a - R.w b = d * v a := by rw [← he]; exact hv a
  apply mul_left_cancel₀ (show d ≠ 0 from R.d_pos.ne')
  calc
    _ = (f i - f j) * (R.w a - R.w b) := by linear_combination he'
    _ = _ := by rw [hva]; ring

lemma model.reflection (h : model G w D) (R : RankLine (mats G) x i j) :
    ∃ t : Lattice r, pairing (w i - w j) t = 2 ∧
      ∃ g ∈ G, ∀ z : Fin r → kˣ, g.val * tor w z * g.inv =
        tor w (fun l => z l / chi z (w i - w j) ^ t l) := by
  obtain ⟨v,hv,ht,hm⟩ := reflection_vec R
  obtain ⟨t,rfl⟩ := h.coordinates v hv
  obtain ⟨g,hg,eg⟩ := R.zi.property.1
  refine ⟨t,?_,g,hg,?_⟩
  · simpa only [grade,pairing,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib] using ht
  intro z
  let z' := fun l => z l / chi z (w i - w j) ^ t l
  have hmove : g.val * tor w z = tor w z' * g.val := by
    ext a b
    rw [eg,tor,tor,Matrix.mul_diagonal,Matrix.diagonal_mul]
    change R.z⁻¹ a b * (chi z (w b)).val = (chi z' (w a)).val * R.z⁻¹ a b
    by_cases hab : R.z⁻¹ a b = 0
    · rw [hab,mul_zero,zero_mul]
    have hχ : chi z' (w a) = chi z (w b) := by
      have ht' : chi z' (w a) = chi z (w a) / chi z (w i - w j) ^ (grade w t a) := by
        rw [grade,← chi_pow, chi, chi]
        simp only [z',div_zpow,Finset.prod_div_distrib,chi]
      rw [ht',div_eq_iff_eq_mul,chi,chi,chi,← Finset.prod_zpow,← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro l _
      have he := reflect_entry R (grade w t) hm hab (fun a => w a l) (h.coord_co l)
      rw [Pi.sub_apply,← zpow_mul, ← zpow_add, mul_comm (_ - _ : ℤ)]
      rw [show w a l = w b l + grade w t a * (w i l - w j l) by omega]
    rw [hχ,mul_comm]
  rw [hmove,Matrix.mul_assoc,g.val_inv,mul_one]

end SatakeData
end
end

section
noncomputable section
namespace SatakeData
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WC
variable {k : Type} [Field k] [IsAlgClosed k] {n r : ℕ} {G : Subgroup (M k n)ˣ}
    {w : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}
    {i j : Fin n} {x : M k n}

lemma model.root_of_entry (h : model G w D) (hx : lie (mats G) x)
    (hij : i ≠ j) (hn : x i j ≠ 0) : ∃ b, (w i - w j,b) ∈ D := by
  obtain ⟨y,hy,hp,hy'⟩ := onWeight_pick (group _) hx hn
  obtain ⟨R⟩ := rank_line (group _) h.irreducible h.isClosed h.param h.maximal h.rank hy hp hij hy'
  obtain ⟨t,hp',ht⟩ := h.reflection R
  refine ⟨t,(h.2.2.2.2.2.2 _ _).mpr ⟨⟨?_,y,pin_of_lie hy ?_ ?_⟩,hp',ht⟩⟩
  · intro he
    have e : pairing (w i - w j) t = 0 := by rw [he]; simp [pairing]
    omega
  · intro e
    exact hy' (by rw [e]; rfl)
  · intro a b hne
    ext l
    exact hp _ _ hne _ (h.coord_co l)

lemma pairing_sub (x y v : Lattice r) :
    pairing (x-y) v = pairing x v - pairing y v := by
  simp only [pairing, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma model.regular (h : model G w D) (v : Lattice r)
    (hr : ∀ d ∈ D, pairing d.1 v ≠ 0) :
    ∀ x, leviLie (mats G) (grade w v) x → diag x := by
  intro x hx i j hij
  by_contra hn
  obtain ⟨b,hb⟩ := h.root_of_entry hx.1 hij hn
  have hn' : grade w v i ≠ grade w v j := by
    intro e
    apply hr _ hb
    exact (pairing_sub _ _ _).trans (sub_eq_zero.mpr e)
  exact hn (hx.2 i j hn')

end SatakeData
end
end

section
noncomputable section
namespace SatakeData
open LiuWeyl LiuWeyl.WG LiuWeyl.WY SatakeData.WeylStep
open scoped Classical

variable {k l : Type} [Field k] [Field l] {n r : ℕ} {G : Subgroup (M k n)ˣ}
    {L : Subgroup (M l n)ˣ} {w u : Fin n → Lattice r}
    {D : Finset (Lattice r × Lattice r)}

namespace WeylStep

/-- A decreasing integer for reflection reduction, without extending the
cocharacter module to a field. -/
def equalities (σ : ModelW L) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => ∀ x, actLinear σ x = x →
    WY.Cycle.diff (group L) p.1 p.2 x = 0

lemma fewer {σ ρ : ModelW L} {i j : Fin n}
    (hf : ∀ x, actLinear σ x = x → WY.Cycle.diff (group L) i j x = 0)
    (ha : ∀ x, actLinear σ x = x → actLinear (ρ * σ) x = x)
    (he : ∃ y, actLinear (ρ * σ) y = y ∧ WY.Cycle.diff (group L) i j y ≠ 0) :
    (equalities (ρ * σ)).card < (equalities σ).card := by
  apply Finset.card_lt_card
  constructor
  · intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun x hx =>
      (Finset.mem_filter.mp hp).2 x (ha x hx)⟩
  · intro hsub
    have h : (i,j) ∈ equalities σ := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩
    obtain ⟨y,hy,hn⟩ := he
    exact hn ((Finset.mem_filter.mp (hsub h)).2 y hy)

lemma fewer_of_reflection [Infinite l] (h : model L u D) {σ ρ : ModelW L} {i j : Fin n}
    {a : Lattice r} (hp : pairing (u i - u j) a = 2)
    (hr : Reflects u ρ (u i - u j) a)
    (hf : ∀ x, actLinear σ x = x → WY.Cycle.diff (group L) i j x = 0) :
    (equalities (ρ * σ)).card < (equalities σ).card := by
  let f := WY.Cycle.diff (group L) i j
  let b : CW (group L) := ⟨grade u a, h.grade_co a⟩
  have hb : f b = 2 := (pairing_sub (u i) (u j) a).symm.trans hp
  have hr' (x : CW (group L)) : actLinear ρ x = x - f x • b := by
    obtain ⟨v,hv⟩ := h.coordinates x.val x.property
    have e : x = (⟨grade u v,h.grade_co v⟩ : CW (group L)) := Subtype.ext hv.symm
    rw [e]
    apply Subtype.ext
    funext t
    change pairing (u (WY.coord ρ t)) v =
      pairing (u t) v - (pairing (u i) v - pairing (u j) v) * pairing (u t) a
    rw [hr t v,pairing_sub,mul_comm (pairing (u t) a)]
  obtain ⟨ha,he⟩ := strict σ ρ f b hb hr' hf
  exact fewer hf ha he

end WeylStep

lemma Aligned.inv [Infinite k] [Infinite l] (h : model G w D)
    (h' : model L u (D.image Prod.swap))
    {γ : ModelW G} {σ : ModelW L} (ha : Aligned w u γ σ) :
    Aligned w u γ⁻¹ σ⁻¹ := by
  intro i j
  have e := ha (WY.coord γ⁻¹ i) (WY.coord σ⁻¹ j)
  rw [← h.coord_mul,← h'.coord_mul,inv_mul_cancel,inv_mul_cancel,h.coord_one,
    h'.coord_one] at e
  exact e.symm

/-- Each Weyl action on the dual model is matched by one on the given
model. The reduction writes it as a product of inverses of root reflections. -/
theorem model.match_weyl [Infinite k] [IsAlgClosed l] (hG : model G w D)
    (hL : model L u (D.image Prod.swap)) (σ : ModelW L) :
    ∃ γ : ModelW G, Aligned w u γ σ := by
  induction σ using (measure fun s : ModelW L => (equalities s).card).wf.induction with
  | h σ ih =>
    by_cases hs : σ = 1
    · subst σ
      exact ⟨1,aligned_one hG hL⟩
    have hc := WC.regular_central (group L) hL.irreducible hL.isClosed hL.param hL.maximal
    obtain ⟨i,j,y,hij,hy,hn,hf⟩ := WY.Cycle.detect_root hc σ hs
    obtain ⟨a,ha⟩ := hL.root_of_entry hy hij hn
    have hd : (a,u i - u j) ∈ D := by
      obtain ⟨d,hd,he⟩ := Finset.mem_image.mp ha
      have ed : d = (a,u i - u j) := congrArg Prod.swap he
      exact ed ▸ hd
    obtain ⟨γ,hγ⟩ := hG.weyl_reflect hd
    obtain ⟨ρ,hρ⟩ := hL.weyl_reflect ha
    have hp := ((hL.2.2.2.2.2.2 (u i - u j) a).mp ha).2.1
    have hp' := ((hG.2.2.2.2.2.2 a (u i - u j)).mp hd).2.1
    have hl : (equalities (ρ * σ)).card < (equalities σ).card :=
      fewer_of_reflection hL hp hρ hf
    obtain ⟨δ,hδ⟩ := ih (ρ * σ) hl
    have ha' : Aligned w u γ ρ := align_reflect hp' hγ hρ
    have he := Aligned.mul hG hL (Aligned.inv hG hL ha') hδ
    rw [inv_mul_cancel_left] at he
    exact ⟨γ⁻¹ * δ,he⟩

end SatakeData
end
end

section
noncomputable section
namespace SatakeData.WeylStep
open LiuWeyl LiuWeyl.WG LiuWeyl.WY

variable {k : Type} [Field k] {n r : ℕ} {G : Subgroup (M k n)ˣ}
    {w : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}

def Active (G : Subgroup (M k n)ˣ) (i j : Fin n) : Prop :=
  i ≠ j ∧ ∃ y, lie (mats G) y ∧ y i j ≠ 0

lemma active_root [IsAlgClosed k] (h : model G w D) {i j : Fin n} (ha : Active G i j) :
    ∃ b, (w i - w j,b) ∈ D := by
  obtain ⟨hne,y,hy,hn⟩ := ha
  exact h.root_of_entry hy hne hn

lemma active_regular [IsAlgClosed k] (h : model G w D) {a : Lattice r}
    (hr : ∀ d ∈ D, pairing d.1 a ≠ 0)
    (i j : Fin n) (ha : Active G i j) : grade w a i ≠ grade w a j := by
  obtain ⟨b,hb⟩ := active_root h ha
  intro he
  exact hr _ hb ((pairing_sub (w i) (w j) a).trans (sub_eq_zero.mpr he))

variable [Infinite k]

lemma moved_entries (σ : ModelW G) (x : WY.Norm (mats G))
    (hx : onT (group G) x = σ.val) (z : CW (group G)) :
    WN.Rel (actLinear σ z).val z.val x.val ∧ WN.Rel z.val (actLinear σ z).val x.val⁻¹ := by
  have hm (c : kˣ) : pt (actLinear σ z).val c = x.val * pt z.val c * x.val⁻¹ := by
    let v : Co (mats G) := ⟨z.val,z.property⟩
    have e := (coord_pt σ v c).symm
    rw [← hx] at e
    exact e
  have hd := (group G).det x.property.1
  constructor
  · apply WN.rel_of_diag
    intro c
    rw [hm,Matrix.nonsing_inv_mul_cancel_right _ _ hd]
  · apply WN.rel_of_diag
    intro c
    rw [hm,← Matrix.mul_assoc,Matrix.nonsing_inv_mul_cancel_left _ _ hd]

/-- Conjugating a nonzero tangent entry picks an entry on which all
cocharacters read the transported pair of degrees at once. -/
lemma active_move (σ : ModelW G) (H : CW (group G))
    (hreg : ∀ i j, Active G i j → H.val i ≠ H.val j)
    (i j : Fin n) (ha : Active G i j) :
    ∃ a b, Active G a b ∧ ∀ z : CW (group G),
      (actLinear σ z).val i = z.val a ∧ (actLinear σ z).val j = z.val b := by
  obtain ⟨x,hx⟩ := σ.property
  have hne := hreg i j ha
  obtain ⟨_,y,hy,hij⟩ := ha
  have hd := (group G).det x.property.1
  let t := x.val⁻¹ * y * x.val
  have ht : lie (mats G) t := by
    have hl := lie_conj (group G) hy ((group G).norm_inv x.property).1
    rw [Matrix.nonsing_inv_nonsing_inv _ hd] at hl
    exact hl
  have he : x.val * t * x.val⁻¹ = y := by
    unfold t
    rw [← Matrix.mul_assoc,Matrix.mul_nonsing_inv_cancel_left _ _ hd,
      Matrix.mul_nonsing_inv_cancel_right _ _ hd]
  have ex : ∃ a b, x.val i a ≠ 0 ∧ t a b ≠ 0 ∧ x.val⁻¹ b j ≠ 0 := by
    by_contra! hno
    apply hij
    rw [← he,Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro b _
    by_cases hz : x.val⁻¹ b j = 0
    · rw [hz,mul_zero]
    suffices hb : (x.val * t) i b = 0 by rw [hb,zero_mul]
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro a _
    by_cases ha : x.val i a = 0
    · rw [ha,zero_mul]
    by_cases hb : t a b = 0
    · rw [hb,mul_zero]
    exact False.elim (hz (hno a b ha hb))
  obtain ⟨a,b,hia,hab,hbj⟩ := ex
  have moved (z : CW (group G)) :
      (actLinear σ z).val i = z.val a ∧ (actLinear σ z).val j = z.val b :=
    ⟨(moved_entries σ x hx z).1 i a hia,((moved_entries σ x hx z).2 b j hbj).symm⟩
  refine ⟨a,b,⟨?_,t,ht,hab⟩,moved⟩
  intro e
  have hi : actLinear σ (actLinear σ⁻¹ H) = H := by
    let v : Co (mats G) := ⟨H.val,H.property⟩
    have hh := (act_mul σ σ⁻¹ v).symm
    rw [mul_inv_cancel] at hh
    exact hh.trans (act_one (h := group G) v)
  have hs := moved (actLinear σ⁻¹ H)
  rw [hi] at hs
  exact hne (hs.1.trans ((congrArg (actLinear σ⁻¹ H).val e).trans hs.2.symm))

end SatakeData.WeylStep
end
end

section
namespace SatakeLeading

section Permutation

variable {I : Type} [Fintype I]

lemma perm_nonincreasing (s : Equiv.Perm I) (v : I → ℤ)
    (h : ∀ i, v (s i) ≤ v i) (i : I) : v (s i) = v i := by
  have he : (∑ j, v (s j)) = ∑ j, v j := Equiv.sum_comp s v
  exact (Finset.sum_eq_sum_iff_of_le (fun j _ => h j)).mp he i (Finset.mem_univ i)

lemma perm_support (s : Equiv.Perm I) (P : I → Prop)
    (h : ∀ i, P i → P (s i)) (i : I) : P (s i) → P i := by
  classical
  let v := fun j => if P j then (0 : ℤ) else 1
  have hm (j : I) : v (s j) ≤ v j := by
    by_cases hj : P j
    · simp [v, hj, h j hj]
    · by_cases hs : P (s j) <;> simp [v, hj, hs]
  intro hj
  by_contra hi
  have he := perm_nonincreasing s v hm i
  simp [v, hj, hi] at he

end Permutation

section Matrices

variable {I k : Type} [Fintype I] [DecidableEq I] [Field k]



def rot (s : Equiv.Perm I) (A : (Matrix I I k)) : (Matrix I I k) := Matrix.of fun i j => A (s i) (s j)

def lead (A : (Matrix I I k)) : (Matrix I I k) := Matrix.diagonal (fun i => A i i)

def upper (h : I → ℤ) (A : (Matrix I I k)) : Prop :=
  ∀ i j, i ≠ j → h i ≤ h j → A i j = 0

lemma rot_mul (s : Equiv.Perm I) (A B : (Matrix I I k)) :
    rot s (A * B) = rot s A * rot s B := by
  ext i j
  simp only [rot, Matrix.of_apply, Matrix.mul_apply]
  exact (Equiv.sum_comp s (fun l => A (s i) l * B l (s j))).symm

lemma rot_one (s : Equiv.Perm I) : rot s (1 : (Matrix I I k)) = 1 := by
  ext i j
  simp [rot, Matrix.one_apply]

lemma lead_one : lead (1 : (Matrix I I k)) = 1 := by
  simp [lead]

lemma lead_rot (s : Equiv.Perm I) (A : (Matrix I I k)) : lead (rot s A) = rot s (lead A) := by
  ext i j
  simp [lead, rot, Matrix.diagonal_apply]

variable {s : Equiv.Perm I} {h : I → ℤ}

lemma rotate_upper {A : Matrix I I k} (ha : upper h A) (hs : ∀ i, h (s i) = h i) :
    upper h (rot s A) := by
  intro i j hij he
  exact ha (s i) (s j) (fun hh => hij (s.injective hh)) (by rw [hs, hs]; exact he)

lemma diag_upper {A : Matrix I I k} (h : I → ℤ) (ha : lead A = A) : upper h A := by
  intro i j hij _
  rw [← ha, lead, Matrix.diagonal_apply_ne _ hij]

lemma multiply_upper {A B : Matrix I I k} (ha : upper h A) (hb : upper h B) : upper h (A*B) := by
  intro i j hij he
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro l _
  by_cases hil : i = l
  · subst l
    rw [hb i j hij he, mul_zero]
  by_cases hl : h i ≤ h l
  · rw [ha i l hil hl, zero_mul]
  have hj : h l < h j := (lt_of_not_ge hl).trans_le he
  have hne : l ≠ j := fun e => hj.ne (congrArg h e)
  rw [hb l j hne hj.le, mul_zero]

lemma diag_mul_entry {A B : Matrix I I k} (ha : upper h A) (hb : upper h B) (i : I) :
    (A*B) i i = A i i * B i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  intro l _ hli
  rcases le_total (h i) (h l) with hl | hl
  · rw [ha i l (Ne.symm hli) hl, zero_mul]
  · rw [hb l i hli hl, mul_zero]

lemma project_mul {A B : Matrix I I k} (ha : upper h A) (hb : upper h B) :
    lead (A*B) = lead A * lead B := by
  rw [lead, lead, lead, Matrix.diagonal_mul_diagonal]
  exact congrArg Matrix.diagonal (funext (diag_mul_entry ha hb))

lemma diag_nz (a : (Matrix I I k)ˣ) (ha : upper h a.val) (ha' : upper h a.inv) (i : I) :
    a.val i i ≠ 0 ∧ a.inv i i ≠ 0 := by
  have hh := diag_mul_entry ha ha' i
  rw [a.val_inv, Matrix.one_apply_eq] at hh
  exact (mul_ne_zero_iff.mp (show a.val i i * a.inv i i ≠ 0 by rw [← hh]; exact one_ne_zero))

/-- In a normalizer matrix each column meets one weight space and each row
    meets one weight space. Heights need not separate the ambient weights. -/
def adapted (h : I → ℤ) (N : (Matrix I I k)) : Prop :=
  (∀ i i' j, N i j ≠ 0 → N i' j ≠ 0 → h i = h i') ∧
  (∀ i j j', N i j ≠ 0 → N i j' ≠ 0 → h j = h j')

lemma adapted.column_height (N : (Matrix I I k)ˣ) (hn : adapted h N.val) :
    ∃ v : I → ℤ, ∀ i j, N.val i j ≠ 0 → h i = v j := by
  have hc (j : I) : ∃ i : I, N.val i j ≠ 0 := by
    have hh : (∑ i, N.inv j i * N.val i j) ≠ 0 := by
      rw [← Matrix.mul_apply, N.inv_val, Matrix.one_apply_eq]
      exact one_ne_zero
    obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hh
    exact ⟨i, (mul_ne_zero_iff.mp hi).2⟩
  choose l hl using hc
  exact ⟨fun j => h (l j), fun i j hij => hn.1 i (l j) j hij (hl j)⟩

lemma adapted.row_product {N Q : (Matrix I I k)} (hn : adapted h N) (hq : upper h Q)
    {i j : I} (hij : N i j ≠ 0) : (N*Q) i j = N i j * Q j j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  intro l _ hlj
  by_cases hil : N i l = 0
  · rw [hil, zero_mul]
  · rw [hq l j hlj (hn.2 i l j hil hij).le, mul_zero]

/-- Compare the heights in a twisted triangular equation and then remove
    every off-diagonal contribution, including at repeated heights. -/
theorem eliminate {P Q : (Matrix I I k)} (N : (Matrix I I k)ˣ)
    (hs : ∀ i, h (s i) = h i) (hn : adapted h N.val)
    (hp : upper h P) (hq : upper h Q) (hq' : ∀ i, Q i i ≠ 0)
    (he : P * rot s N.val = N.val * Q) :
    lead P * rot s N.val = N.val * lead Q := by
  classical
  obtain ⟨v,hv⟩ := adapted.column_height N hn
  have hbound (j : I) : v (s j) ≤ v j := by
    have ncol : (∑ i, N.inv j i * N.val i j) ≠ 0 := by
      rw [← Matrix.mul_apply, N.inv_val, Matrix.one_apply_eq]
      exact one_ne_zero
    obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero ncol
    have hij := (mul_ne_zero_iff.mp hi).2
    have hsum : (∑ l, P i l * rot s N.val l j) ≠ 0 := by
      rw [← Matrix.mul_apply, he, hn.row_product hq hij]
      exact mul_ne_zero hij (hq' j)
    obtain ⟨l,_,hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
    have ha := (mul_ne_zero_iff.mp hl).1
    have hb : N.val (s l) (s j) ≠ 0 := (mul_ne_zero_iff.mp hl).2
    rw [← hv _ _ hb, hs l, ← hv _ _ hij]
    by_cases hil : i = l
    · rw [hil]
    · exact le_of_not_gt (fun hlt => ha (hp i l hil hlt.le))
  have hv' := perm_nonincreasing s v hbound
  have step (i j : I) (hij : N.val i j ≠ 0) :
      P i i * N.val (s i) (s j) = N.val i j * Q j j := by
    have hprod : (P * rot s N.val) i j = P i i * N.val (s i) (s j) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
      · rfl
      intro l _ hli
      by_cases hz : rot s N.val l j = 0
      · rw [hz, mul_zero]
      have hval : h l = v j := by
        rw [← hs l, ← hv' j]
        exact hv _ _ hz
      rw [hp i l hli.symm ((hv i j hij).trans hval.symm).le, zero_mul]
    rw [← hprod, he, hn.row_product hq hij]
  have mer (i j : I) (hij : N.val i j ≠ 0) : N.val (s i) (s j) ≠ 0 :=
    (mul_ne_zero_iff.mp (show P i i * N.val (s i) (s j) ≠ 0 by
      rw [step i j hij]; exact mul_ne_zero hij (hq' j))).2
  ext i j
  rw [lead, lead, Matrix.diagonal_mul, Matrix.mul_diagonal]
  change P i i * N.val (s i) (s j) = N.val i j * Q j j
  by_cases hij : N.val i j = 0
  · have hzero : N.val (s i) (s j) = 0 := by
      by_contra hnz
      exact (perm_support (Equiv.prodCongr s s) (fun z => N.val z.1 z.2 ≠ 0)
        (fun z => mer z.1 z.2) (i,j) hnz) hij
    rw [hzero, hij, mul_zero, zero_mul]
  exact step i j hij

def leadUnit (p : (Matrix I I k)ˣ) (hp : upper h p.val) (hp' : upper h p.inv) : (Matrix I I k)ˣ where
  val := lead p.val
  inv := lead p.inv
  val_inv := by rw [← project_mul hp hp', p.val_inv, lead_one]
  inv_val := by rw [← project_mul hp' hp, p.inv_val, lead_one]

lemma twist_iff (X : (Matrix I I k)ˣ) {Z W : (Matrix I I k)} (s : Equiv.Perm I) :
    W = X.val * Z * rot s X.inv ↔ W * rot s X.val = X.val * Z := by
  constructor
  · intro he
    rw [he, mul_assoc, ← rot_mul, X.inv_val, rot_one, mul_one]
  · intro he
    rw [← he, mul_assoc, ← rot_mul, X.val_inv, rot_one, mul_one]

lemma unpack (p n q : (Matrix I I k)ˣ) {Z W : (Matrix I I k)} (s : Equiv.Perm I) :
    W = (p*n*q).val * Z * rot s (p*n*q).inv ↔
    (p.inv * W * rot s p.val) * rot s n.val = n.val * (q.val * Z * rot s q.inv) := by
  rw [twist_iff]
  change W * rot s (p.val * n.val * q.val) = (p.val * n.val * q.val) * Z ↔ _
  constructor
  · intro he
    have hv := congrArg (fun x : (Matrix I I k) => p.inv * x * rot s q.inv) he
    simp only [rot_mul, mul_assoc] at hv
    rw [← rot_mul s q.val q.inv, q.val_inv, rot_one, mul_one,
      ← mul_assoc p.inv p.val, p.inv_val, one_mul] at hv
    simpa only [mul_assoc] using hv
  · intro he
    have hv := congrArg (fun x : (Matrix I I k) => p.val * x * rot s q.val) he
    simp only [mul_assoc] at hv
    rw [← mul_assoc p.val p.inv, p.val_inv, one_mul,
      ← rot_mul s q.inv q.val, q.inv_val, rot_one, mul_one] at hv
    simpa only [rot_mul, mul_assoc] using hv

/-- For a twisted conjugacy between torus points, any compatible Bruhat
    factorization gives a conjugator using only the normalizer factor and the
    diagonal Levi parts. No regularity of the two points is required. -/
theorem normalizer (p n q : (Matrix I I k)ˣ) {Z W : (Matrix I I k)}
    (hs : ∀ i, h (s i) = h i) (hn : adapted h n.val)
    (hp : upper h p.val) (hp' : upper h p.inv)
    (hq : upper h q.val) (hq' : upper h q.inv)
    (hz : lead Z = Z) (hw : lead W = W) (hnz : ∀ i, Z i i ≠ 0)
    (he : W = (p*n*q).val * Z * rot s (p*n*q).inv) :
    let d := leadUnit p hp hp' * n * leadUnit q hq hq'
    W = d.val * Z * rot s d.inv := by
  have huz := diag_upper h hz
  have huw := diag_upper h hw
  have hP := multiply_upper (multiply_upper hp' huw) (rotate_upper hp hs)
  have hQ := multiply_upper (multiply_upper hq huz) (rotate_upper hq' hs)
  have hQ' (i : I) : (q.val * Z * rot s q.inv) i i ≠ 0 := by
    rw [diag_mul_entry (multiply_upper hq huz) (rotate_upper hq' hs), diag_mul_entry hq huz]
    exact mul_ne_zero (mul_ne_zero (diag_nz q hq hq' i).1 (hnz i))
      (diag_nz q hq hq' (s i)).2
  have hr := eliminate n hs hn hP hQ hQ' ((unpack p n q s).mp he)
  rw [project_mul (multiply_upper hp' huw) (rotate_upper hp hs), project_mul hp' huw, lead_rot, hw,
      project_mul (multiply_upper hq huz) (rotate_upper hq' hs), project_mul hq huz, lead_rot, hz] at hr
  exact (unpack (leadUnit p hp hp') n (leadUnit q hq hq') s).mpr hr

lemma diagonal_entries {X Y N : (Matrix I I k)} (hx : lead X = X) (hy : lead Y = Y)
    (he : X * N = N * Y) (i j : I) (hn : N i j ≠ 0) : X i i = Y j j := by
  have hh : lead X * N = N * lead Y := by rw [hx, hy, he]
  have hv := congrArg (fun A : (Matrix I I k) => A i j) hh
  change (lead X * N) i j = (N * lead Y) i j at hv
  rw [lead, lead, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm (N i j)] at hv
  exact mul_right_cancel₀ hn hv

lemma adapted_of_normalizer (T : Subgroup (Matrix I I k)ˣ)
    (hd : ∀ x ∈ T, lead x.val = x.val)
    (hh : ∀ i j, (∀ x ∈ T, x.val i i = x.val j j) → h i = h j)
    {N : (Matrix I I k)ˣ} (hn : N ∈ (Subgroup.normalizer T)) : adapted h N.val := by
  constructor
  · intro i l j hij hlj
    apply hh
    intro x hx
    have hy := (Subgroup.mem_normalizer_iff''.mp hn x).mp hx
    have he : x.val * N.val = N.val * (N⁻¹ * x * N).val := by
      change x.val * N.val = N.val * (N.inv * x.val * N.val)
      rw [← mul_assoc, ← mul_assoc, N.val_inv, one_mul]
    exact (diagonal_entries (hd x hx) (hd _ hy) he i j hij).trans
      (diagonal_entries (hd x hx) (hd _ hy) he l j hlj).symm
  · intro i j l hij hil
    apply hh
    intro x hx
    have hy := (Subgroup.mem_normalizer_iff.mp hn x).mp hx
    have he : (N * x * N⁻¹).val * N.val = N.val * x.val := by
      change N.val * x.val * N.inv * N.val = N.val * x.val
      rw [mul_assoc, N.inv_val, mul_one]
    exact (diagonal_entries (hd _ hy) (hd x hx) he i j hij).symm.trans
      (diagonal_entries (hd _ hy) (hd x hx) he i l hil)

/-- The group-level result.  The conjugator stays in the original matrix
    group and normalizes its actual torus, even with repeated weights. -/
theorem twisted_orbit (L T : Subgroup (Matrix I I k)ˣ) (ht : T ≤ L)
    (hd : ∀ x ∈ T, lead x.val = x.val)
    (hh : ∀ i j, (∀ x ∈ T, x.val i i = x.val j j) → h i = h j)
    (hs : ∀ i, h (s i) = h i)
    (p n q z w : (Matrix I I k)ˣ) (hn : n ∈ L) (hnt : n ∈ (Subgroup.normalizer T))
    (hz : z ∈ T) (hw : w ∈ T)
    (hp : upper h p.val) (hp' : upper h p.inv)
    (hq : upper h q.val) (hq' : upper h q.inv)
    (hpt : leadUnit p hp hp' ∈ T) (hqt : leadUnit q hq hq' ∈ T)
    (he : w.val = (p*n*q).val * z.val * rot s (p*n*q).inv) :
    ∃ a ∈ L, a ∈ (Subgroup.normalizer T) ∧ w.val = a.val * z.val * rot s a.inv := by
  have hu : upper h z.inv := diag_upper h (hd _ (T.inv_mem hz))
  have nz (i : I) := (diag_nz z (diag_upper h (hd z hz)) hu i).1
  have hpN : leadUnit p hp hp' ∈ Subgroup.normalizer T := (Subgroup.le_normalizer (H := T)) hpt
  have hqN : leadUnit q hq hq' ∈ Subgroup.normalizer T := (Subgroup.le_normalizer (H := T)) hqt
  have full : leadUnit p hp hp' * n * leadUnit q hq hq' ∈ Subgroup.normalizer T :=
    by
      let U : Subgroup (Matrix I I k)ˣ := Subgroup.normalizer (T : Set (Matrix I I k)ˣ)
      exact U.mul_mem (U.mul_mem hpN hnt) hqN
  refine ⟨leadUnit p hp hp' * n * leadUnit q hq hq',
    L.mul_mem (L.mul_mem (ht hpt) hn) (ht hqt),
    full,
    ?_⟩
  exact normalizer p n q hs (adapted_of_normalizer T hd hh hnt) hp hp' hq hq'
    (hd z hz) (hd w hw) nz he

end Matrices

end SatakeLeading
end

section
noncomputable section
namespace SatakeData
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WC LiuWeyl.WN SatakeLeading
variable {k : Type} [Field k] [IsAlgClosed k] {n r : ℕ} {G : Subgroup (M k n)ˣ}
    {w : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}

lemma model.borel (h : model G w D) {v : Lattice r}
    (hr : ∀ d ∈ D, pairing d.1 v ≠ 0)
    {a : Fin n → ℤ} (ha : General (mats G) a)
    (href : ∀ i j, grade w v i < grade w v j → a i < a j)
    {x : M k n} (hx : x ∈ mats G) (hu : High a 0 x) :
    SatakeLeading.upper (grade w v) x ∧ T (mats G) (lead x) := by
  let p := ray a x 0
  have hp : T (mats G) p :=
    ray_diag (group G) h.isClosed h.param h.maximal ha.1 ha.2 hx hu
  have hi : T (mats G) p⁻¹ := ((tor_group (group G)).group _ hp).2.1
  have ht : p = lead x := by
    apply diag_ext hp.2 (fun _ _ e => Matrix.diagonal_apply_ne _ e)
    intro i
    simp [p,WC.ray,SatakeLeading.lead]
  refine ⟨?_,ht ▸ hp⟩
  have hf : High a 1 (x * p⁻¹ - 1) := by
    intro i j hij
    rw [Matrix.sub_apply,← Matrix.mul_nonsing_inv _ ((group G).det hp.1),sub_eq_zero]
    have he : x i j = p i j := by
      change _ = x i j * (0:k)^(a i - a j).toNat
      rw [Int.toNat_eq_zero.mpr (by omega),pow_zero,mul_one]
    rw [diag_eq hi.2,Matrix.mul_diagonal, Matrix.mul_diagonal,he]
  have hd : ∀ y, leviLie (mats G) (-(grade w v)) y → diag y := by
    intro y hy
    exact h.regular v hr y ⟨hy.1,fun i j ne => hy.2 _ _ (fun e => ne (neg_injective e))⟩
  have he : ∀ i j, (-grade w v) i < (-grade w v) j → (-a) i < (-a) j := by
    intro i j e
    exact neg_lt_neg (href j i (neg_lt_neg_iff.mp e))
  have hl := lower_refine (group G) h.isClosed ((group G).co_neg (h.grade_co v))
    ((group G).co_neg ha.1) he hd (((group G).group _ hx).2.2 _ hi.1) (negLower.mpr hf)
  intro i j ne le
  have h0 := hl i j (neg_le_neg le)
  rw [Matrix.one_apply_ne ne] at h0
  have eh : x i j = (x * p⁻¹ * p) i j := congrArg (fun m : M k n => m i j)
    (Matrix.nonsing_inv_mul_cancel_right p x ((group G).det hp.1)).symm
  rw [eh]
  have hm (y : M k n) : (y*p) i j = y i j * p j j := by
    rw [diag_eq hp.2,Matrix.mul_diagonal,Matrix.diagonal_apply_eq]
  rw [hm,h0,zero_mul]

end SatakeData
end
end

section
noncomputable section
namespace SatakeData
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WC SatakeLeading
variable {k : Type} [Field k] {n r : ℕ} {G : Subgroup (M k n)ˣ}
    {w : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}

def torGroup (G : Subgroup (M k n)ˣ) : Subgroup (M k n)ˣ where
  carrier := {x | T (mats G) x.val}
  one_mem' := (tor_group (group G)).one
  mul_mem' := fun {a b} ha hb =>
    ((tor_group (group G)).group _ ha).2.2 _ hb
  inv_mem' := by
    intro x hx
    change T (mats G) (x⁻¹).val
    rw [Matrix.coe_units_inv]
    exact ((tor_group (group G)).group _ hx).2.1

lemma of_mem_mats {x : (M k n)ˣ} (hx : x.val ∈ mats G) : x ∈ G := by
  obtain ⟨y,hy,he⟩ := hx
  exact (Units.ext he : y = x) ▸ hy

lemma torGroup_le (G : Subgroup (M k n)ˣ) : torGroup G ≤ G :=
  fun _ hx => of_mem_mats (show T (mats G) _ from hx).1

lemma normal_torGroup {a : (M k n)ˣ} (ha : normal (mats G) a.val) :
    a ∈ Subgroup.normalizer (torGroup G) := by
  rw [Subgroup.mem_normalizer_iff]
  intro x
  constructor
  · intro hx
    change T (mats G) (a.val * x.val * (a⁻¹).val)
    rw [Matrix.coe_units_inv]
    exact ha.2.1 _ hx
  · intro hx
    have he : a⁻¹ * (a * x * a⁻¹) * a ∈ torGroup G := by
      change T (mats G) ((a⁻¹).val * (a * x * a⁻¹).val * a.val)
      rw [Matrix.coe_units_inv]
      exact ha.2.2 _ hx
    rw [show a⁻¹ * (a * x * a⁻¹) * a = x by group] at he
    exact he

lemma same_grade [Infinite k] {a : Lattice r} (ha : co (mats G) (grade w a))
    (i j : Fin n) (he : ∀ x ∈ torGroup G, x.val i i = x.val j j) :
    grade w a i = grade w a j := by
  apply zpow_eq_ext (k := k)
  intro c
  obtain ⟨x,hx,hxy⟩ := ha c
  have ht : x ∈ torGroup G := by
    change T (mats G) x.val
    rw [hxy]
    exact ⟨ha c,pt_diag _ _⟩
  have eq := he x ht
  rw [hxy,pt,Matrix.diagonal_apply_eq,Matrix.diagonal_apply_eq] at eq
  exact eq

theorem model.twisted_normalizer [IsAlgClosed k] (h : model G w D)
    (a : Lattice r) (hr : ∀ d ∈ D, pairing d.1 a ≠ 0) (s : Equiv.Perm (Fin n))
    (hs : ∀ i, grade w a (s i) = grade w a i) {z z' : Fin r → kˣ}
    (he : ∃ b : G, tor w z' = b.val.val * tor w z * rot s b.val.inv) :
    ∃ b ∈ G, b ∈ Subgroup.normalizer (torGroup G) ∧
      tor w z' = b.val * tor w z * rot s b.inv := by
  obtain ⟨b,hb⟩ := he
  obtain ⟨v,hv,href⟩ := refine_order (group G) (h.grade_co a)
  obtain ⟨p,q,y,hp,hq,hp₀,hq₀,hy,e⟩ := bruhat (group G) h.irreducible h.isClosed
    h.param h.maximal h.rank _ hv.1 _ (mats_mem b.property)
  obtain ⟨P,hP,rfl⟩ := hp
  obtain ⟨Q,hQ,rfl⟩ := hq
  obtain ⟨Y,hY,ey⟩ := hy.1
  have hy' : normal (mats G) Y.val := ey.symm ▸ hy
  have eb : b.val = P * Y * Q := by
    apply Units.ext
    change b.val.val = P.val * Y.val * Q.val
    rw [ey,e]
  have upper_inv (x : (M k n)ˣ) (hx : x ∈ G) (hu : WN.High v 0 x.val) :
      SatakeLeading.upper (grade w a) x.inv := by
    change SatakeLeading.upper _ (x⁻¹).val
    apply (h.borel hr hv href (mats_mem (G.inv_mem hx)) ?_).1
    rw [Matrix.coe_units_inv]
    exact hu.inv x.isUnit
  obtain ⟨hp,hp'⟩ := h.borel hr hv href (mats_mem hP) hp₀
  obtain ⟨hq,hq'⟩ := h.borel hr hv href (mats_mem hQ) hq₀
  obtain ⟨Z,hZ,ez⟩ := h.2.2.2.2.1 z
  obtain ⟨W,hW,ew⟩ := h.2.2.2.2.1 z'
  have hz : Z ∈ torGroup G := by
    change T (mats G) Z.val
    exact ⟨mats_mem hZ, ez.symm ▸ tor_diag w z⟩
  have hw : W ∈ torGroup G := by
    change T (mats G) W.val
    exact ⟨mats_mem hW, ew.symm ▸ tor_diag w z'⟩
  rw [eb,← ez,← ew] at hb
  rw [← ew,← ez]
  exact twisted_orbit G (torGroup G) (torGroup_le G)
    (fun x hx => (diag_eq (show T (mats G) x.val from hx).2).symm)
    (same_grade (h.grade_co a)) hs P Y Q Z W hY (normal_torGroup hy') hz hw
    hp (upper_inv P hP hp₀) hq (upper_inv Q hQ hq₀) hp' hq' hb

end SatakeData
end
end

section
noncomputable section
namespace SatakeData
open LiuWeyl LiuWeyl.WG LiuWeyl.WY

variable {k l : Type} [Field k] [Field l] {n r : ℕ} {G : Subgroup (M k n)ˣ}
    {L : Subgroup (M l n)ˣ} {w u : Fin n → Lattice r}
    {D : Finset (Lattice r × Lattice r)}

lemma torGroup_normal {x : (M k n)ˣ} (hx : x ∈ G)
    (hn : x ∈ Subgroup.normalizer (torGroup G)) : normal (mats G) x.val := by
  have aux {y : (M k n)ˣ} (hy : y ∈ Subgroup.normalizer (torGroup G))
      (t : M k n) (ht : T (mats G) t) : T (mats G) (y.val * t * (y⁻¹).val) := by
    obtain ⟨z,_,rfl⟩ := ht.1
    exact (Subgroup.mem_normalizer_iff.mp hy z).mp (show z ∈ torGroup G from ht)
  refine ⟨mats_mem hx,?_,?_⟩
  · intro t ht
    have e := aux hn t ht
    rw [Matrix.coe_units_inv] at e
    exact e
  · intro t ht
    have hxi : x⁻¹ ∈ Subgroup.normalizer (torGroup G) :=
      (Subgroup.normalizer (↑(torGroup G) : Set (M k n)ˣ)).inv_mem hn
    have e := aux hxi t ht
    rw [inv_inv,Matrix.coe_units_inv] at e
    exact e

/-- Matrix representative of the matched Weyl action, stated directly on
nonzero entries so that repeated torus weights cause no choice of basis. -/
theorem model.match_normal [Infinite k] [IsAlgClosed l]
    (hG : model G w D) (hL : model L u (D.image Prod.swap))
    {x : (M l n)ˣ} (hx : x ∈ L) (hxn : x ∈ Subgroup.normalizer (torGroup L)) :
    ∃ y ∈ G, y ∈ Subgroup.normalizer (torGroup G) ∧
      ∀ i j a b, y.val i a ≠ 0 → x.val j b ≠ 0 → pairing (w a) (u b) = pairing (w i) (u j) := by
  let X : WY.Norm (mats L) := ⟨x.val,torGroup_normal hx hxn⟩
  let σ : ModelW L := ⟨onT (group L) X, X, rfl⟩
  obtain ⟨γ,hγ⟩ := hG.match_weyl hL σ
  obtain ⟨Y,hY⟩ := γ.property
  obtain ⟨y,hy,ey⟩ := Y.property.1
  have hyn : normal (mats G) y.val := ey.symm ▸ Y.property
  refine ⟨y,hy,normal_torGroup hyn,?_⟩
  intro i j a b hia hjb
  rw [ey] at hia
  have he := hγ i j
  rw [hG.coord_entry Y γ hY hia,hL.coord_entry X σ rfl (i := j) (a := b) hjb] at he
  exact he

end SatakeData
end
end

section
noncomputable section
namespace SatakeData
open LiuWeyl LiuWeyl.WG LiuWeyl.WY WeylStep

variable {k : Type} [Field k] {n r : ℕ} {G : Subgroup (M k n)ˣ}
    {w : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}

namespace WeylStep

/-- A nonidentity Weyl element reverses the sign of some positive root.
If it preserved all positive signs, averaging powers would be regular. -/
theorem sign_flip [Infinite k] (hc : RegularCentral (mats G))
    (σ : ModelW G) (hs : σ ≠ 1) (H : CW (group G))
    (hreg : ∀ i j, Active G i j → H.val i ≠ H.val j) :
    ∃ i j, Active G i j ∧ H.val j < H.val i ∧
      (actLinear σ H).val i < (actLinear σ H).val j := by
  haveI := wg_finite (group G)
  let A := actLinear σ
  let m := orderOf σ
  have hm : 0 < m := orderOf_pos σ
  have ha : A ^ m = 1 := (WY.Cycle.pow_period σ (pow_orderOf_eq_one σ)).1
  let W := (∑ i ∈ Finset.range m, A ^ i) H
  have hfix : A W = W := WY.Cycle.fixed_sum ha H
  have hsum (i : Fin n) : W.val i = ∑ t ∈ Finset.range m, ((A^t) H).val i := by
    change WY.Cycle.coordL (group G) i ((∑ t ∈ Finset.range m, A ^ t) H) = _
    rw [LinearMap.sum_apply,map_sum] <;> rfl
  by_contra! bad
  have step (i j : Fin n) (hij : Active G i j) (hp : H.val j < H.val i) :
      (A H).val j < (A H).val i := by
    obtain ⟨a,b,hab,hmove⟩ := active_move σ H hreg i j hij
    have he := hmove H
    exact lt_of_le_of_ne (bad i j hij hp) (fun hz =>
      hreg a b hab (he.1.symm.trans (hz.symm.trans he.2)))
  have pos (t : ℕ) (i j : Fin n) (hij : Active G i j) (hp : H.val j < H.val i) :
      ((A^t) H).val j < ((A^t) H).val i := by
    induction t generalizing i j with
    | zero => rw [pow_zero,one_apply_eq_self]; exact hp
    | succ t ih =>
      obtain ⟨a,b,hab,hmove⟩ := active_move σ H hreg i j hij
      have h0 := step i j hij hp
      change (actLinear σ H).val j < (actLinear σ H).val i at h0
      rw [(hmove H).1,(hmove H).2] at h0
      rw [pow_succ',mul_apply_eq_comp]
      exact ((hmove _).2.trans_lt ((ih a b hab h0).trans_eq (hmove _).1.symm))
  have neg (t : ℕ) (i j : Fin n) (hij : Active G i j) (he : W.val i = W.val j) :
      ((A^t) H).val i < ((A^t) H).val j := by
    induction t generalizing i j with
    | zero =>
      rw [pow_zero,one_apply_eq_self]
      apply lt_of_not_ge
      intro hle
      have hp := lt_of_le_of_ne hle (hreg i j hij).symm
      have hlt : W.val j < W.val i := by
        rw [hsum,hsum]
        exact Finset.sum_lt_sum (fun s _ => (pos s i j hij hp).le)
          ⟨0,Finset.mem_range.mpr hm,pos 0 i j hij hp⟩
      exact hlt.ne he.symm
    | succ t ih =>
      obtain ⟨a,b,hab,hmove⟩ := active_move σ H hreg i j hij
      have hw := hmove W
      change (A W).val i = W.val a ∧ (A W).val j = W.val b at hw
      rw [hfix] at hw
      have h0 := hw.1.symm.trans (he.trans hw.2)
      rw [pow_succ',mul_apply_eq_comp]
      exact ((hmove _).1.trans_lt ((ih a b hab h0).trans_eq (hmove _).2.symm))
  obtain ⟨i,j,y,hij,hy,hn,hkill⟩ := WY.Cycle.detect_root hc σ hs
  have hact : Active G i j := ⟨hij,y,hy,hn⟩
  have he : W.val i = W.val j := sub_eq_zero.mp (hkill W hfix)
  have hlt : W.val i < W.val j := by
    rw [hsum,hsum]
    exact Finset.sum_lt_sum (fun s _ => (neg s i j hact he).le)
      ⟨0,Finset.mem_range.mpr hm,neg 0 i j hact he⟩
  exact hlt.ne he

end WeylStep

def PosRoots (D : Finset (Lattice r × Lattice r)) (h : Lattice r) :=
  D.filter fun d => 0 < pairing d.1 h

def SimpleRoot (D : Finset (Lattice r × Lattice r)) (h : Lattice r)
    (d : Lattice r × Lattice r) : Prop :=
  d ∈ PosRoots D h ∧ ∀ a ∈ PosRoots D h, ∀ b ∈ PosRoots D h, d.1 ≠ a.1 + b.1

lemma pair_left_add (a b h : Lattice r) :
    pairing (a + b) h = pairing a h + pairing b h := by
  simp only [pairing,Pi.add_apply,add_mul,Finset.sum_add_distrib]

lemma simple_negative (h h' : Lattice r) {d : Lattice r × Lattice r}
    (hd : d ∈ PosRoots D h) (hn : pairing d.1 h' < 0) :
    ∃ e, SimpleRoot D h e ∧ pairing e.1 h' < 0 := by
  induction d using (measure fun a : Lattice r × Lattice r =>
    (pairing a.1 h).toNat).wf.induction with
  | h d ih =>
    by_cases hs : SimpleRoot D h d
    · exact ⟨d,hs,hn⟩
    have hbad : ¬ ∀ a ∈ PosRoots D h, ∀ b ∈ PosRoots D h, d.1 ≠ a.1 + b.1 :=
      fun h0 => hs ⟨hd,h0⟩
    push Not at hbad
    obtain ⟨a,ha,b,hb,he⟩ := hbad
    have ha' : 0 < pairing a.1 h := (Finset.mem_filter.mp ha).2
    have hb' : 0 < pairing b.1 h := (Finset.mem_filter.mp hb).2
    have hp : pairing d.1 h = pairing a.1 h + pairing b.1 h := by rw [he,pair_left_add]
    rw [he,pair_left_add] at hn
    by_cases hl : pairing a.1 h' < 0
    · exact ih a (show (pairing a.1 h).toNat < (pairing d.1 h).toNat by omega) ha hl
    exact ih b (show (pairing b.1 h).toNat < (pairing d.1 h).toNat by omega) hb (by omega)

theorem model.simple_descent [IsAlgClosed k] (hG : model G w D) (h h' : Lattice r)
    (hr : ∀ d ∈ D, pairing d.1 h ≠ 0) {y : (M k n)ˣ} (hy : y ∈ G)
    (hyn : y ∈ Subgroup.normalizer (torGroup G)) (hnt : y ∉ torGroup G)
    (he : WN.Rel (grade w h') (grade w h) y.val) :
    ∃ d, SimpleRoot D h d ∧ pairing d.1 h' < 0 := by
  let Y : WY.Norm (mats G) := ⟨y.val,torGroup_normal hy hyn⟩
  let σ : ModelW G := ⟨onT (group G) Y,Y,rfl⟩
  let H : CW (group G) := ⟨grade w h,hG.grade_co h⟩
  have hs : σ ≠ 1 := by
    intro h1
    apply hnt
    have hm := mats_mem hy
    obtain ⟨t,ht⟩ := hG.diag_of_comm hm (fun t => by
      let m : Torus (mats G) := ⟨tor w t,hG.2.2.2.2.1 t,tor_diag w t⟩
      have h0 := congrArg (fun z : ModelW G => (z.val m).val * y.val) h1
      change y.val * tor w t * y.val⁻¹ * y.val = tor w t * y.val at h0
      rw [Matrix.nonsing_inv_mul_cancel_right _ _ ((group G).det hm)] at h0
      exact h0)
    exact ⟨hm,ht.symm ▸ tor_diag w t⟩
  have hmove (i) : (actLinear σ H).val i = grade w h' i := by
    obtain ⟨π,hπ⟩ := WY.nz_perm y.val ((group G).det (mats_mem hy))
    exact ((moved_entries σ Y rfl H).1 i _ (hπ i)).trans (he i _ (hπ i)).symm
  have hc := WC.regular_central (group G) hG.irreducible hG.isClosed hG.param hG.maximal
  obtain ⟨i,j,hij,hp,hn⟩ := sign_flip hc σ hs H (active_regular hG hr)
  obtain ⟨b,hb⟩ := active_root hG hij
  rw [hmove,hmove] at hn
  apply simple_negative h h' (d := (w i - w j,b))
  · refine Finset.mem_filter.mpr ⟨hb,?_⟩
    change 0 < pairing (w i - w j) h
    rw [pairing_sub]
    exact sub_pos.mpr hp
  · change pairing (w i - w j) h' < 0
    rw [pairing_sub]
    exact sub_neg.mpr hn

end SatakeData
end
end

section
noncomputable section
namespace SatakeData
open LiuWeyl LiuWeyl.WG LiuWeyl.WY SatakeLeading

variable {k l : Type} [Field k] [Field l] {n r : ℕ} {G : Subgroup (M k n)ˣ}
    {L : Subgroup (M l n)ˣ} {w u : Fin n → Lattice r}
    {D : Finset (Lattice r × Lattice r)}

lemma model.pair_ext (h : model G w D) {a b : Lattice r}
    (he : ∀ i, pairing (w i) a = pairing (w i) b) : a = b := by
  funext j
  obtain ⟨c,hc⟩ := h.2.2.2.1 (Pi.single j 1)
  have e : pairing (Pi.single j 1) a = pairing (Pi.single j 1) b := by
    rw [show (Pi.single j 1 : Lattice r) = _ from funext hc,pairing_combo,pairing_combo]
    simp only [he]
  simpa [pairing,Pi.single_apply] using e

lemma twisted_support (τ : Equiv.Perm (Fin n)) {x : (M l n)ˣ} {z z' : Fin r → lˣ}
    (he : tor u z' = x.val * tor u z * rot τ x.inv) :
    ∀ j b, x.val (τ j) (τ b) ≠ 0 → x.val j b ≠ 0 := by
  have hm : tor u z' * rot τ x.val = x.val * tor u z := by
    rw [he,Matrix.mul_assoc,← rot_mul,x.inv_val,rot_one,mul_one]
  intro j b hne hz
  have h0 := congrArg (fun A : M l n => A j b) hm
  change (tor u z' * rot τ x.val) j b = (x.val * tor u z) j b at h0
  rw [tor,tor,Matrix.diagonal_mul,Matrix.mul_diagonal,hz,zero_mul] at h0
  exact mul_ne_zero (chi z' (u j)).ne_zero hne h0

/-- It suffices for the second matrix to have the same row weights. -/
lemma model.row_weights_tor (hG : model G w D) {y y' : (M k n)ˣ}
    (hy : y ∈ G) (hy' : y' ∈ G)
    (hw : ∀ i a b, y.val i a ≠ 0 → y'.val i b ≠ 0 → w a = w b)
    (hw' : ∀ i a b, y.val i a ≠ 0 → y.val i b ≠ 0 → w a = w b) :
    y⁻¹ * y' ∈ torGroup G := by
  obtain ⟨π,hπ⟩ := WY.nz_perm y.val ((group G).det (mats_mem hy))
  have hm (t : Fin r → kˣ) : Commute (y⁻¹ * y').val (tor w t) := by
    let F := Matrix.diagonal fun i => (chi t (w (π i))).val
    have move (m : M k n) (hc : ∀ i b, m i b ≠ 0 → w (π i) = w b) :
        m * tor w t = F * m := by
      ext i b
      rw [tor,Matrix.mul_diagonal]
      unfold F
      rw [Matrix.diagonal_mul]
      by_cases hs : m i b = 0
      · rw [hs,zero_mul,mul_zero]
      · rw [hc i b hs,mul_comm]
    have ey := move y.val (fun i b => hw' i (π i) b (hπ i))
    have ey' := move y'.val (fun i b => hw i (π i) b (hπ i))
    have hi : y.inv * F = tor w t * y.inv := by
      calc
        _ = y.inv * F * (y.val * y.inv) := by rw [y.val_inv,mul_one]
        _ = _ := by
          rw [← Matrix.mul_assoc,Matrix.mul_assoc y.inv F y.val,← ey,
            ← Matrix.mul_assoc y.inv y.val,y.inv_val,one_mul]
    change y.inv * y'.val * tor w t = tor w t * (y.inv * y'.val)
    rw [Matrix.mul_assoc,ey',← Matrix.mul_assoc y.inv F,hi,Matrix.mul_assoc]
  have hmem := mats_mem (G.mul_mem (G.inv_mem hy) hy')
  obtain ⟨t,ht⟩ := hG.diag_of_comm hmem hm
  change T (mats G) (y⁻¹ * y').val
  exact ⟨hmem,ht.symm ▸ tor_diag w t⟩

lemma match_tor_of_support (hG : model G w D) (hL : model L u (D.image Prod.swap))
    (σ τ : Equiv.Perm (Fin n))
    (hp : ∀ i j, pairing (w (σ i)) (u (τ j)) = pairing (w i) (u j))
    {x : (M l n)ˣ} (hx : x ∈ L)
    (hs : ∀ j b, x.val (τ j) (τ b) ≠ 0 → x.val j b ≠ 0)
    {y y' : (M k n)ˣ} (hy : y ∈ G) (hy' : y' ∈ G)
    (hmatch : ∀ i j a b, y.val i a ≠ 0 → x.val j b ≠ 0 →
      pairing (w a) (u b) = pairing (w i) (u j))
    (hrot : ∀ i a, y'.val (σ i) (σ a) ≠ 0 → y.val i a ≠ 0) :
    y⁻¹ * y' ∈ torGroup G := by
  have hmatch' : ∀ i j a b, y'.val i a ≠ 0 → x.val j b ≠ 0 →
      pairing (w a) (u b) = pairing (w i) (u j) := by
    intro i j a b
    obtain ⟨i,rfl⟩ := σ.surjective i
    obtain ⟨j,rfl⟩ := τ.surjective j
    obtain ⟨a,rfl⟩ := σ.surjective a
    obtain ⟨b,rfl⟩ := τ.surjective b
    intro h1 h2
    rw [hp,hp]
    exact hmatch i j a b (hrot i a h1) (hs j b h2)
  obtain ⟨π,hπ⟩ := WY.nz_perm x.val ((group L).det (mats_mem hx))
  have aux (m : M k n) (hm : ∀ i j a b, m i a ≠ 0 → x.val j b ≠ 0 →
      pairing (w a) (u b) = pairing (w i) (u j)) :
      ∀ i a c, y.val i a ≠ 0 → m i c ≠ 0 → w a = w c := by
    intro i a c hia hic
    apply hL.pair_ext
    intro b
    obtain ⟨j,rfl⟩ := π.surjective b
    rw [pair_flip (u (π j)) (w a),pair_flip (u (π j)) (w c)]
    exact (hmatch i j a (π j) hia (hπ j)).trans (hm i j c (π j) hic (hπ j)).symm
  exact hG.row_weights_tor hy hy' (aux y'.val hmatch') (aux y.val hmatch)

theorem match_twisted_tor (hG : model G w D) (hL : model L u (D.image Prod.swap))
    (σ τ : Equiv.Perm (Fin n))
    (hp : ∀ i j, pairing (w (σ i)) (u (τ j)) = pairing (w i) (u j))
    {x : (M l n)ˣ} (hx : x ∈ L) {z z' : Fin r → lˣ}
    (he : tor u z' = x.val * tor u z * rot τ x.inv)
    {y y' : (M k n)ˣ} (hy : y ∈ G) (hy' : y' ∈ G)
    (hmatch : ∀ i j a b, y.val i a ≠ 0 → x.val j b ≠ 0 →
      pairing (w a) (u b) = pairing (w i) (u j))
    (hrot : ∀ i a, y'.val (σ i) (σ a) ≠ 0 → y.val i a ≠ 0) :
    y⁻¹ * y' ∈ torGroup G :=
  match_tor_of_support hG hL σ τ hp hx (twisted_support τ he) hy hy' hmatch hrot

end SatakeData
end
end

section
noncomputable section
namespace SatakeData
open LiuWeyl LiuWeyl.WG LiuWeyl.WY SatakeLeading

variable {k l : Type} [Field k] [Field l] {n r : ℕ} {G : Subgroup (M k n)ˣ}
    {L : Subgroup (M l n)ˣ} {w u : Fin n → Lattice r}
    {D : Finset (Lattice r × Lattice r)}

lemma pair_right_add (x a b : Lattice r) :
    pairing x (a + b) = pairing x a + pairing x b := by
  simp only [pairing,Pi.add_apply,mul_add,Finset.sum_add_distrib]

lemma pair_right_smul (x : Lattice r) (c : ℤ) (a : Lattice r) :
    pairing x (c • a) = c * pairing x a := by
  simp only [pairing,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma lattice_lift (hL : model L u D) (π ρ : Equiv.Perm (Fin n))
    (hp : ∀ i j, pairing (w (π i)) (u (ρ j)) = pairing (w i) (u j)) :
    ∀ e : Lattice r, ∃ e' : Lattice r, ∀ i, pairing (w i) e' = pairing (w (π i)) e := by
  intro e
  obtain ⟨c,hc⟩ := hL.2.2.2.1 e
  refine ⟨fun j => ∑ i, c i * u (ρ.symm i) j,?_⟩
  intro i
  rw [show e = _ from funext hc,pair_flip (w i),pair_flip (w (π i)),
    pairing_combo (fun t => u (ρ.symm t)) c,pairing_combo u c]
  apply Finset.sum_congr rfl
  intro j _
  have he := hp i (ρ.symm j)
  rw [Equiv.apply_symm_apply] at he
  rw [pair_flip (u (ρ.symm j)),pair_flip (u j),he]

lemma lattice_equiv (hG : model G w D) (hL : model L u (D.image Prod.swap))
    (π ρ : Equiv.Perm (Fin n))
    (hp : ∀ i j, pairing (w (π i)) (u (ρ j)) = pairing (w i) (u j)) :
    ∃ A : Lattice r ≃ₗ[ℤ] Lattice r, ∀ e i, pairing (w i) (A e) = pairing (w (π i)) e := by
  choose f hf using lattice_lift hL π ρ hp
  have hp' (i j) : pairing (w (π.symm i)) (u (ρ.symm j)) = pairing (w i) (u j) := by
    simpa only [Equiv.apply_symm_apply] using (hp (π.symm i) (ρ.symm j)).symm
  choose g hg using lattice_lift hL π.symm ρ.symm hp'
  let A : Lattice r ≃ₗ[ℤ] Lattice r :=
    { toFun := f
      invFun := g
      left_inv := by
        intro e
        apply hG.pair_ext
        intro i
        rw [hg,hf,Equiv.apply_symm_apply]
      right_inv := by
        intro e
        apply hG.pair_ext
        intro i
        rw [hf,hg,Equiv.symm_apply_apply]
      map_add' := by
        intro e v
        apply hG.pair_ext
        intro i
        rw [hf,pair_right_add,pair_right_add,hf,hf]
      map_smul' := by
        intro c e
        change f (c • e) = c • f e
        apply hG.pair_ext
        intro i
        rw [hf,pair_right_smul,pair_right_smul,hf] }
  exact ⟨A,hf⟩

theorem match_lattice (hG : model G w D) (hL : model L u (D.image Prod.swap))
    {x : (M l n)ˣ} {y : (M k n)ˣ} (hx : x ∈ L) (hy : y ∈ G)
    (hm : ∀ i j a b, y.val i a ≠ 0 → x.val j b ≠ 0 →
      pairing (w a) (u b) = pairing (w i) (u j)) :
    ∃ A : Lattice r ≃ₗ[ℤ] Lattice r,
      (∀ e i a, y.val i a ≠ 0 → pairing (w i) (A e) = pairing (w a) e) ∧
      (∀ j b, x.val j b ≠ 0 → A (u b) = u j) := by
  obtain ⟨π,hπ⟩ := WY.nz_perm y.val ((group G).det (mats_mem hy))
  obtain ⟨ρ,hρ⟩ := WY.nz_perm x.val ((group L).det (mats_mem hx))
  obtain ⟨A,hA⟩ := lattice_equiv hG hL π ρ (fun i j => hm i j _ _ (hπ i) (hρ j))
  refine ⟨A,?_,?_⟩
  · intro e i a hia
    have hw : w (π i) = w a := by
      apply hL.pair_ext
      intro b
      obtain ⟨j,rfl⟩ := ρ.surjective b
      rw [pair_flip (u (ρ j)) (w (π i)),pair_flip (u (ρ j)) (w a)]
      exact (hm i j _ _ (hπ i) (hρ j)).trans (hm i j _ _ hia (hρ j)).symm
    rw [hA,hw]
  · intro j b hjb
    apply hG.pair_ext
    intro i
    rw [hA]
    exact hm i j _ _ (hπ i) hjb

theorem match_fixed (hG : model G w D) (hL : model L u (D.image Prod.swap))
    (σ τ : Equiv.Perm (Fin n))
    (hp : ∀ i j, pairing (w (σ i)) (u (τ j)) = pairing (w i) (u j))
    {x : (M l n)ˣ} {y : (M k n)ˣ} (hx : x ∈ L) (hy : y ∈ G)
    {z z' : Fin r → lˣ} (he : tor u z' = x.val * tor u z * rot τ x.inv)
    (hm : ∀ i j a b, y.val i a ≠ 0 → x.val j b ≠ 0 →
      pairing (w a) (u b) = pairing (w i) (u j))
    {A : Lattice r ≃ₗ[ℤ] Lattice r}
    (hA : ∀ e i a, y.val i a ≠ 0 → pairing (w i) (A e) = pairing (w a) e)
    {e : Lattice r} (hf : ∀ i, grade w e (σ i) = grade w e i) :
    ∀ i, grade w (A e) (σ i) = grade w (A e) i := by
  obtain ⟨π,hπ⟩ := WY.nz_perm y.val ((group G).det (mats_mem hy))
  obtain ⟨ρ,hρ⟩ := WY.nz_perm x.val ((group L).det (mats_mem hx))
  intro i
  have hw : w (π (σ i)) = w (σ (π i)) := by
    apply hL.pair_ext
    intro b
    obtain ⟨j,rfl⟩ := ρ.surjective b
    have hm' (c d : Fin n) (hs : x.val c d ≠ 0) :
        pairing (w (σ (π i))) (u d) = pairing (w (σ i)) (u c) := by
      obtain ⟨c,rfl⟩ := τ.surjective c
      obtain ⟨d,rfl⟩ := τ.surjective d
      rw [hp,hp]
      exact hm i c _ _ (hπ i) (twisted_support τ he c d hs)
    rw [pair_flip (u (ρ j)) (w (π (σ i))),pair_flip (u (ρ j)) (w (σ (π i)))]
    exact (hm (σ i) j _ _ (hπ (σ i)) (hρ j)).trans (hm' j _ (hρ j)).symm
  unfold grade
  rw [hA e _ _ (hπ (σ i)),hA e _ _ (hπ i),hw]
  exact hf _

end SatakeData
end
end

section
noncomputable section
namespace SatakeData
open LiuWeyl LiuWeyl.WG LiuWeyl.WY SatakeLeading

variable {k l : Type} [Field k] [Field l] {n r : ℕ} {G : Subgroup (M k n)ˣ}
    {L : Subgroup (M l n)ˣ} {w u : Fin n → Lattice r}
    {D : Finset (Lattice r × Lattice r)}

lemma linear_combo (A : Lattice r ≃ₗ[ℤ] Lattice r) (v : Fin n → Lattice r)
    (c : Fin n → ℤ) :
    A (fun j => ∑ i, c i * v i j) = fun j => ∑ i, c i * A (v i) j := by
  have he : (fun j => ∑ i, c i * v i j) = ∑ i, c i • v i := by
    funext j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [he,map_sum]
  funext j
  simp only [Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul]

lemma fixed_combo (hG : model G w D) (σ τ : Equiv.Perm (Fin n))
    (hp : ∀ i j, pairing (w (σ i)) (u (τ j)) = pairing (w i) (u j))
    {v : Lattice r} (hf : ∀ i, grade w v (σ i) = grade w v i)
    {c : Fin n → ℤ} (hc : ∀ j, v j = ∑ i, c i * u i j) :
    (fun j => ∑ i, c i * u (τ i) j) = v := by
  apply hG.pair_ext
  intro i
  obtain ⟨i,rfl⟩ := σ.surjective i
  rw [show pairing (w (σ i)) v = pairing (w i) v from hf i,
    show v = _ from funext hc,pair_flip (w (σ i)),pair_flip (w i),
    pairing_combo (fun j => u (τ j)) c,pairing_combo u c]
  apply Finset.sum_congr rfl
  intro j _
  rw [pair_flip (u (τ j)),pair_flip (u j),hp]

lemma fixed_entry (τ : Equiv.Perm (Fin n)) {x x₀ : (M l n)ˣ} {s z z' : Fin r → lˣ}
    (he : tor u z' = x.val * tor u z * rot τ x.inv)
    (hr : rot τ x₀.val = x₀.val) (hd : (x * x₀⁻¹).val = tor u s) :
    ∀ j b, x₀.val j b ≠ 0 → x.val j b ≠ 0 ∧
      chi z' (u j) * chi s (u (τ j)) = chi z (u b) * chi s (u j) := by
  have hx : x.val = tor u s * x₀.val := by
    rw [← hd]
    change x.val = x.val * x₀.inv * x₀.val
    rw [Matrix.mul_assoc,x₀.inv_val,mul_one]
  have hx' (j b) : x.val j b = (chi s (u j)).val * x₀.val j b := by
    rw [hx,tor,Matrix.diagonal_mul]
  have hm : tor u z' * rot τ x.val = x.val * tor u z := by
    rw [he,Matrix.mul_assoc,← rot_mul,x.inv_val,rot_one,mul_one]
  intro j b hne
  refine ⟨by rw [hx']; exact mul_ne_zero (chi s (u j)).ne_zero hne,?_⟩
  have hrot : x₀.val (τ j) (τ b) = x₀.val j b :=
    congrArg (fun m : M l n => m j b) hr
  have h0 := congrArg (fun m : M l n => m j b) hm
  change (tor u z' * rot τ x.val) j b = (x.val * tor u z) j b at h0
  rw [tor,tor,Matrix.diagonal_mul,Matrix.mul_diagonal,rot,Matrix.of_apply,hx',hx',hrot] at h0
  apply Units.ext
  apply mul_right_cancel₀ hne
  rw [Units.val_mul,Units.val_mul]
  calc
    _ = (chi s (u j)).val * x₀.val j b * (chi z (u b)).val := by
      rw [mul_assoc]
      exact h0
    _ = _ := by ring

/-- The torus factor between the original normalizer and its fixed
representative cancels on every invariant character. -/
theorem match_character (hG : model G w D) (hL : model L u (D.image Prod.swap))
    (σ τ : Equiv.Perm (Fin n))
    (hp : ∀ i j, pairing (w (σ i)) (u (τ j)) = pairing (w i) (u j))
    {x : (M l n)ˣ} {z z' : Fin r → lˣ}
    (he : tor u z' = x.val * tor u z * rot τ x.inv)
    {A : Lattice r ≃ₗ[ℤ] Lattice r}
    (hA : ∀ j b, x.val j b ≠ 0 → A (u b) = u j)
    {e : Lattice r} (hf : ∀ i, grade w (A e) (σ i) = grade w (A e) i)
    {x₀ : (M l n)ˣ} (hx₀ : x₀ ∈ L) (hr : rot τ x₀.val = x₀.val)
    (ht : x * x₀⁻¹ ∈ torGroup L) :
    chi z' (A e) = chi z e := by
  have ht' : T (mats L) (x * x₀⁻¹).val := ht
  obtain ⟨s,hs⟩ := hL.diag_of_comm ht'.1 (fun t => comm_diag ht'.2 (tor_diag u t))
  obtain ⟨π,hπ⟩ := WY.nz_perm x₀.val ((group L).det (mats_mem hx₀))
  have hm (j) := fixed_entry τ he hr hs j (π j) (hπ j)
  obtain ⟨c,hc⟩ := hL.2.2.2.1 (A e)
  have hv : (fun j => ∑ i, c i * u i j) = A e := (funext hc).symm
  have hvτ := fixed_combo hG σ τ hp hf hc
  have hvπ : (fun j => ∑ i, c i * u (π i) j) = e := by
    apply A.injective
    rw [linear_combo A (fun i => u (π i)) c]
    have hp' (i) : A (u (π i)) = u i := hA i _ (hm i).1
    simp only [hp']
    exact hv
  suffices hmul : chi z' (A e) * chi s (A e) = chi z e * chi s (A e) from mul_right_cancel hmul
  calc
    _ = chi z' (fun j => ∑ i, c i * u i j) *
        chi s (fun j => ∑ i, c i * u (τ i) j) := by rw [hv,hvτ]
    _ = chi z (fun j => ∑ i, c i * u (π i) j) *
        chi s (fun j => ∑ i, c i * u i j) := by
      rw [chi_combo z' u c]
      rw [chi_combo s (fun i => u (τ i)) c,chi_combo z (fun i => u (π i)) c,chi_combo s u c]
      rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      rw [← mul_zpow,← mul_zpow,(hm i).2]
    _ = _ := by rw [hvπ,hv]

end SatakeData
end
end
