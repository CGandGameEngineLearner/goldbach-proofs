import Mathlib

/-!
Linear action of `Γ` on weights and cocharacters, finite root datum facts,
positive roots, simple roots, `Γ`-orbits of simple roots, and fundamental
`Γ`-fixed rational cocharacters `b_O ∈ B₁`.
-/

namespace V4LRU.RootData
noncomputable section

open scoped BigOperators Classical

def pair {r : ℕ} (a b : Fin r → ℤ) : ℤ := ∑ i, a i * b i

def ev {r : ℕ} {R : Type} [Field R] (t : Fin r → Rˣ) (x : Fin r → ℤ) : Rˣ :=
  ∏ i, t i ^ x i

def Tmat {n r : ℕ} {R : Type} [Field R] (w : Fin n → Fin r → ℤ) (t : Fin r → Rˣ) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.diagonal fun i => (ev t (w i)).val

def coord {n : ℕ} {R : Type} (a b : Matrix (Fin n) (Fin n) R) (i : Bool × Fin n × Fin n) : R :=
  if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2

def pin {n r : ℕ} {R : Type} [Field R] (H : Subgroup (Matrix (Fin n) (Fin n) R)ˣ)
    (m : Fin n → Fin r → ℤ) (a : Fin r → ℤ) (t : Matrix (Fin n) (Fin n) R) : Prop :=
  t ≠ 0 ∧ (∀ i j, t i j ≠ 0 → m i - m j = a) ∧
  ∀ f : MvPolynomial (Bool × Fin n × Fin n) R,
    (∀ x ∈ H, MvPolynomial.eval (coord x.val x.inv) f = 0) →
    (MvPolynomial.eval₂ (Polynomial.C : R →+* Polynomial R)
      (fun i => Polynomial.C (coord (1 : Matrix (Fin n) (Fin n) R) 1 i) +
      (Polynomial.X : Polynomial R) * Polynomial.C (coord t (-t) i)) f).coeff 1 = 0

def Model {n r : ℕ} (R : Type) [Field R] (G : Subgroup (Matrix (Fin n) (Fin n) R)ˣ)
    (w : Fin n → Fin r → ℤ) (D : Finset ((Fin r → ℤ) × (Fin r → ℤ))) : Prop :=
  let van := fun f : MvPolynomial (Bool × Fin n × Fin n) R =>
    ∀ g ∈ G, MvPolynomial.eval (coord g.val g.inv) f = 0
  let root := fun a : Fin r → ℤ => a ≠ 0 ∧ ∃ A, pin G w a A
  (∀ f h, van (f * h) → van f ∨ van h) ∧
  (∀ g : (Matrix (Fin n) (Fin n) R)ˣ,
    (∀ f, van f → MvPolynomial.eval (coord g.val g.inv) f = 0) → g ∈ G) ∧
  (∀ N : Subgroup G, N.Normal → (∀ g ∈ N, (g.val.val - 1) ^ n = 0) → N = ⊥) ∧
  (∀ a : Fin r → ℤ, ∃ e : Fin n → ℤ, ∀ j, a j = ∑ i, e i * w i j) ∧
  (∀ t : (Fin r → Rˣ), ∃ g ∈ G, g.val = Tmat w t) ∧
  (∀ g ∈ G, (∀ t : (Fin r → Rˣ), Commute g.val (Tmat w t)) → ∃ t, g.val = Tmat w t) ∧
  (∀ a b : Fin r → ℤ, (a, b) ∈ D ↔ root a ∧ pair a b = 2 ∧
    ∃ g ∈ G, ∀ t : (Fin r → Rˣ), g.val * Tmat w t * g.inv =
      Tmat w (fun i => t i / ev t a ^ b i))

lemma pair_comm {r : ℕ} (a b : Fin r → ℤ) : pair a b = pair b a := by
  unfold pair; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma pair_add_left {r : ℕ} (a b c : Fin r → ℤ) : pair (a + b) c = pair a c + pair b c := by
  unfold pair; simp [add_mul, Finset.sum_add_distrib]

lemma pair_add_right {r : ℕ} (a b c : Fin r → ℤ) : pair a (b + c) = pair a b + pair a c := by
  rw [pair_comm, pair_add_left, pair_comm b, pair_comm c]

lemma pair_sub_left {r : ℕ} (a b c : Fin r → ℤ) : pair (a - b) c = pair a c - pair b c := by
  unfold pair; simp [sub_mul, Finset.sum_sub_distrib]

lemma pair_sub_right {r : ℕ} (a b c : Fin r → ℤ) : pair a (b - c) = pair a b - pair a c := by
  rw [pair_comm, pair_sub_left, pair_comm b, pair_comm c]

lemma pair_neg_left {r : ℕ} (a b : Fin r → ℤ) : pair (-a) b = -pair a b := by
  unfold pair; simp [Finset.sum_neg_distrib]

lemma pair_neg_right {r : ℕ} (a b : Fin r → ℤ) : pair a (-b) = -pair a b := by
  rw [pair_comm, pair_neg_left, pair_comm]

lemma pair_smul_left {r : ℕ} (c : ℤ) (a b : Fin r → ℤ) : pair (c • a) b = c * pair a b := by
  unfold pair; simp [Finset.mul_sum, mul_assoc]

lemma pair_smul_right {r : ℕ} (c : ℤ) (a b : Fin r → ℤ) : pair a (c • b) = c * pair a b := by
  rw [pair_comm, pair_smul_left, pair_comm]

lemma ev_add {r : ℕ} {R : Type} [Field R] (t : Fin r → Rˣ) (a b : Fin r → ℤ) :
    ev t (a + b) = ev t a * ev t b := by
  unfold ev; rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => zpow_add (t i) (a i) (b i)

lemma ev_sub {r : ℕ} {R : Type} [Field R] (t : Fin r → Rˣ) (a b : Fin r → ℤ) :
    ev t (a - b) = ev t a / ev t b := by
  unfold ev; rw [← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i _ => zpow_sub (t i) (a i) (b i)

lemma ev_neg {r : ℕ} {R : Type} [Field R] (t : Fin r → Rˣ) (a : Fin r → ℤ) :
    ev t (-a) = (ev t a)⁻¹ := by
  unfold ev; rw [← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun i _ => zpow_neg (t i) (a i)

lemma ev_zero {r : ℕ} {R : Type} [Field R] (t : Fin r → Rˣ) : ev t 0 = 1 := by
  simp [ev]

lemma ev_single {r : ℕ} {R : Type} [Field R] (t : Fin r → Rˣ) (j : Fin r) (m : ℤ) :
    ev t (Pi.single j m) = t j ^ m := by
  unfold ev
  rw [Finset.prod_eq_single j]
  · simp
  · intro i _ hi; simp [Pi.single_eq_of_ne hi]
  · intro hj; exact absurd (Finset.mem_univ j) hj

lemma ev_mul {r : ℕ} {R : Type} [Field R] (s t : Fin r → Rˣ) (a : Fin r → ℤ) :
    ev (s * t) a = ev s a * ev t a := by
  unfold ev; rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => mul_zpow (s i) (t i) (a i)

lemma zpow_sum_eq {α G : Type*} [CommGroup G] (s : Finset α) (x : G) (f : α → ℤ) :
    x ^ (∑ i ∈ s, f i) = ∏ i ∈ s, x ^ f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add, ih]

lemma finset_prod_zpow {α G : Type*} [CommGroup G] (s : Finset α) (f : α → G) (n : ℤ) :
    (∏ i ∈ s, f i) ^ n = ∏ i ∈ s, f i ^ n := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, mul_zpow, ih]

lemma ev_eq_imp_eq {r : ℕ} {B : Type} [Field B] [IsAlgClosed B]
    {a b : Fin r → ℤ} (h : ∀ t : Fin r → Bˣ, ev t a = ev t b) : a = b := by
  funext j
  have hdiff : ∀ z : Bˣ, z ^ (a j - b j) = 1 := by
    intro z
    let t : Fin r → Bˣ := Pi.mulSingle j z
    have h1 := h t
    have ha : ev t a = z ^ a j := by
      unfold ev; rw [Finset.prod_eq_single j]
      · simp [t]
      · intro i _ hi; simp [t, Pi.mulSingle_eq_of_ne hi]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hb : ev t b = z ^ b j := by
      unfold ev; rw [Finset.prod_eq_single j]
      · simp [t]
      · intro i _ hi; simp [t, Pi.mulSingle_eq_of_ne hi]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [ha, hb] at h1
    rw [zpow_sub, h1, mul_inv_cancel]
  set m := a j - b j with hm
  by_contra hne
  have hpos : 0 < m.natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)
  have hpow : ∀ z : B, z ≠ 0 → z ^ m.natAbs = 1 := by
    intro z hz
    have h1 := hdiff (Units.mk0 z hz)
    have h2 : (Units.mk0 z hz) ^ m.natAbs = 1 := by
      rcases Int.natAbs_eq m with hme | hme
      · rw [hme] at h1; exact_mod_cast h1
      · rw [hme, zpow_neg, inv_eq_one] at h1; exact_mod_cast h1
    exact congrArg Units.val h2
  let poly : Polynomial B := Polynomial.X ^ m.natAbs - 1
  have hpoly_ne : poly ≠ 0 := by
    intro hz
    have hdeg := congrArg (fun f : Polynomial B => f.coeff m.natAbs) hz
    simp only [poly, Polynomial.coeff_sub, Polynomial.coeff_X_pow, ite_true,
      Polynomial.coeff_one, Polynomial.coeff_zero] at hdeg
    have h0 : m.natAbs ≠ 0 := hpos.ne'
    simp [h0] at hdeg
  have hfin : (Set.univ : Set B).Finite := by
    have hsub : (Set.univ : Set B) ⊆ insert (0 : B) (poly.roots.toFinset : Set B) := by
      intro z _
      by_cases hz : z = 0
      · exact Set.mem_insert_iff.mpr (Or.inl hz)
      · refine Set.mem_insert_of_mem _ ?_
        simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne,
          Polynomial.IsRoot.def, poly, Polynomial.eval_sub, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_one, sub_eq_zero]
        exact hpow z hz
    exact ((poly.roots.toFinset.finite_toSet).insert 0).subset hsub
  exact Set.infinite_univ hfin

lemma Tmat_mul {n r : ℕ} {R : Type} [Field R] (w : Fin n → Fin r → ℤ) (s t : Fin r → Rˣ) :
    Tmat w s * Tmat w t = Tmat w (s * t) := by
  unfold Tmat
  rw [Matrix.diagonal_mul_diagonal]
  congr 1; funext i
  rw [ev_mul, Units.val_mul]

lemma Tmat_one {n r : ℕ} {R : Type} [Field R] (w : Fin n → Fin r → ℤ) :
    Tmat w (1 : Fin r → Rˣ) = 1 := by
  unfold Tmat; simp [ev, Matrix.diagonal_one]

lemma Tmat_unit_inv {n r : ℕ} {R : Type} [Field R] (w : Fin n → Fin r → ℤ)
    (t : Fin r → Rˣ) (g : (Matrix (Fin n) (Fin n) R)ˣ) (hg : g.val = Tmat w t) :
    g.inv = Tmat w t⁻¹ := by
  have hmul : g.val * Tmat w t⁻¹ = 1 := by
    rw [hg, Tmat_mul, show t * t⁻¹ = 1 from mul_inv_cancel t, Tmat_one]
  calc g.inv = g.inv * 1 := (mul_one _).symm
    _ = g.inv * (g.val * Tmat w t⁻¹) := by rw [hmul]
    _ = (g.inv * g.val) * Tmat w t⁻¹ := by rw [mul_assoc]
    _ = Tmat w t⁻¹ := by rw [g.inv_val, one_mul]

lemma conj_Tmat_apply {n r : ℕ} {R : Type} [Field R] (w : Fin n → Fin r → ℤ)
    (t : Fin r → Rˣ) (g : (Matrix (Fin n) (Fin n) R)ˣ) (hg : g.val = Tmat w t)
    (x : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (g.val * x * g.inv) i j = (ev t (w i - w j)).val * x i j := by
  rw [Tmat_unit_inv w t g hg, hg]
  simp only [Tmat, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hinv : ev t⁻¹ (w j) = (ev t (w j))⁻¹ := by
    unfold ev; rw [← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun k _ => inv_zpow (t k) (w j k)
  rw [ev_sub, div_eq_mul_inv, hinv, Units.val_mul]
  ring

/-- Extract the linear weight action `α` and dual cocharacter action `β` of `Γ`. -/
theorem extract_actions {n r : ℕ} {B : Type} [Field B] [IsAlgClosed B]
    {Γ : Type} [Group Γ]
    (w : Fin n → Fin r → ℤ) (D : Finset ((Fin r → ℤ) × (Fin r → ℤ)))
    (G : Subgroup (Matrix (Fin n) (Fin n) B)ˣ)
    (σ : Γ →* Equiv.Perm (Fin n))
    (hmd : Model B G w D)
    (hstab : ∀ g : Γ, ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j) :
    ∃ (α β : Γ →* ((Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ))),
      (∀ g i, α g (w i) = w (σ g i)) ∧
      (∀ g x y, pair (α g x) (β g y) = pair x y) ∧
      (∀ g i e, pair (w (σ g i)) (β g e) = pair (w i) e) ∧
      (∀ g ∈ σ.ker, α g = 1 ∧ β g = 1) ∧
      (∀ g d, d ∈ D → (α g d.1, β g d.2) ∈ D) := by
  have hw_span := hmd.2.2.2.1
  have htor := hmd.2.2.2.2.1
  have hmax := hmd.2.2.2.2.2.1
  have hroots := hmd.2.2.2.2.2.2
  have hbasis : ∀ k : Fin r, ∃ e : Fin n → ℤ,
      ∀ j, Pi.single (M := fun _ : Fin r => ℤ) k 1 j = ∑ i, e i * w i j :=
    fun k => hw_span (Pi.single (M := fun _ : Fin r => ℤ) k 1)
  choose e_bas he_bas using hbasis
  have hspan_eq : ∀ {f₁ f₂ : (Fin r → ℤ) →ₗ[ℤ] (Fin r → ℤ)},
      (∀ i, f₁ (w i) = f₂ (w i)) → f₁ = f₂ := by
    intro f₁ f₂ h
    apply LinearMap.ext; intro x
    obtain ⟨e, he⟩ := hw_span x
    have hx : x = ∑ i, e i • w i := by
      funext j; simp [he j, Finset.sum_apply, smul_eq_mul]
    rw [hx, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, h i]
  have hperm_mat : ∀ (g : Γ) (x : (Matrix (Fin n) (Fin n) B)ˣ), x ∈ G →
      ∃ y ∈ G, (∀ i j, y.val (σ g i) (σ g j) = x.val i j) ∧
        (∀ i j, y.inv (σ g i) (σ g j) = x.inv i j) := by
    intro g x hx
    obtain ⟨y, hyG, hy⟩ := hstab g x hx
    refine ⟨y, hyG, hy, ?_⟩
    let yi : Matrix (Fin n) (Fin n) B := Matrix.of fun i j => x.inv (σ g⁻¹ i) (σ g⁻¹ j)
    have hmul : y.val * yi = 1 := by
      ext i j
      simp only [Matrix.mul_apply, yi, Matrix.of_apply, Matrix.one_apply]
      have h1 : ∀ k, y.val i k = x.val (σ g⁻¹ i) (σ g⁻¹ k) := by
        intro k
        have hperm : σ g (σ g⁻¹ i) = i := by
          rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
        have hperm' : σ g (σ g⁻¹ k) = k := by
          rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
        simpa only [hperm, hperm'] using hy (σ g⁻¹ i) (σ g⁻¹ k)
      have hsum2 : ∑ k : Fin n, y.val i k * x.inv (σ g⁻¹ k) (σ g⁻¹ j) =
          (x.val * x.inv) (σ g⁻¹ i) (σ g⁻¹ j) := by
        simp only [Matrix.mul_apply]
        calc ∑ k, y.val i k * x.inv (σ g⁻¹ k) (σ g⁻¹ j)
            = ∑ k, x.val (σ g⁻¹ i) (σ g⁻¹ k) * x.inv (σ g⁻¹ k) (σ g⁻¹ j) :=
              Finset.sum_congr rfl fun k _ => by rw [h1 k]
          _ = ∑ k, x.val (σ g⁻¹ i) k * x.inv k (σ g⁻¹ j) :=
              Equiv.sum_comp (σ g⁻¹) (fun k => x.val (σ g⁻¹ i) k * x.inv k (σ g⁻¹ j))
      rw [hsum2, x.val_inv, Matrix.one_apply]
      simp [(σ g⁻¹).injective.eq_iff]
    have hyi : y.inv = yi := by
      calc y.inv = y.inv * 1 := (mul_one _).symm
        _ = y.inv * (y.val * yi) := by rw [hmul]
        _ = (y.inv * y.val) * yi := by rw [mul_assoc]
        _ = yi := by rw [y.inv_val, one_mul]
    intro i j
    rw [hyi]
    have h1 : σ g⁻¹ (σ g i) = i := by
      rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
    have h2 : σ g⁻¹ (σ g j) = j := by
      rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
    simp [yi, h1, h2]
  have hlin_exists : ∀ g : Γ, ∃ f : (Fin r → ℤ) →ₗ[ℤ] (Fin r → ℤ), ∀ i, f (w i) = w (σ g i) := by
    intro g
    let u : Fin r → Fin r → ℤ := fun k j => ∑ i : Fin n, e_bas k i * w (σ g i) j
    let f : (Fin r → ℤ) →ₗ[ℤ] (Fin r → ℤ) :=
      { toFun := fun x j => ∑ k : Fin r, x k * u k j
        map_add' := fun x y => by ext j; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun c x => by ext j; simp [Finset.mul_sum, mul_assoc] }
    refine ⟨f, fun i => ?_⟩
    apply ev_eq_imp_eq (B := B)
    intro t
    obtain ⟨x, hxG, hxval⟩ := htor t
    obtain ⟨y, hyG, hyval⟩ := hstab g⁻¹ x hxG
    have hydiag : ∀ p q : Fin n, y.val p q =
        if p = q then (ev t (w (σ g p))).val else 0 := by
      intro p q
      have h1 := hyval (σ g p) (σ g q)
      have hsp : σ g⁻¹ (σ g p) = p := by
        rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
      have hsq : σ g⁻¹ (σ g q) = q := by
        rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
      rw [hsp, hsq, hxval] at h1
      rw [h1, Tmat, Matrix.diagonal_apply]
      by_cases hpq : p = q
      · subst hpq; simp
      · have hne : σ g p ≠ σ g q := fun h => hpq ((σ g).injective h)
        simp [hpq, hne]
    have hycomm : ∀ s : Fin r → Bˣ, Commute y.val (Tmat w s) := by
      intro s
      change y.val * Tmat w s = Tmat w s * y.val
      ext p q
      simp only [Matrix.mul_apply, Tmat, Matrix.diagonal_apply, hydiag]
      by_cases hpq : p = q
      · subst hpq
        simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
          Finset.mem_univ, ite_true]
        ring
      · simp [hpq, mul_ite, ite_mul]
    obtain ⟨s, hs⟩ := hmax y hyG hycomm
    have hsw : ∀ p : Fin n, ev s (w p) = ev t (w (σ g p)) := by
      intro p
      have hp := congrFun (congrFun hs p) p
      rw [hydiag p p, Tmat, Matrix.diagonal_apply_eq] at hp
      exact Units.ext (by simpa only [ite_true] using hp.symm)
    have hsk : ∀ k : Fin r, s k = ev t (u k) := by
      intro k
      calc s k = ∏ j : Fin r, s j ^ Pi.single (M := fun _ : Fin r => ℤ) k 1 j := by
              rw [Finset.prod_eq_single k]
              · simp
              · intro j _ hj; simp [Pi.single_eq_of_ne hj]
              · intro hk; exact absurd (Finset.mem_univ k) hk
        _ = ∏ j : Fin r, s j ^ (∑ p : Fin n, e_bas k p * w p j) :=
              Finset.prod_congr rfl fun j _ => by rw [he_bas k j]
        _ = ∏ p : Fin n, (ev s (w p)) ^ e_bas k p := by
              unfold ev
              calc ∏ j, s j ^ (∑ p, e_bas k p * w p j)
                  = ∏ j, ∏ p, s j ^ (e_bas k p * w p j) :=
                    Finset.prod_congr rfl fun j _ => by rw [zpow_sum_eq]
                _ = ∏ p, ∏ j, (s j ^ w p j) ^ e_bas k p := by
                    rw [Finset.prod_comm]
                    exact Finset.prod_congr rfl fun p _ =>
                      Finset.prod_congr rfl fun j _ => by rw [mul_comm, zpow_mul]
                _ = ∏ p, (∏ j, s j ^ w p j) ^ e_bas k p :=
                    Finset.prod_congr rfl fun p _ => by rw [← finset_prod_zpow]
        _ = ∏ p : Fin n, (ev t (w (σ g p))) ^ e_bas k p :=
              Finset.prod_congr rfl fun p _ => by rw [hsw p]
        _ = ev t (u k) := by
              unfold ev u
              calc ∏ p, (∏ j, t j ^ w (σ g p) j) ^ e_bas k p
                  = ∏ p, ∏ j, t j ^ (e_bas k p * w (σ g p) j) :=
                    Finset.prod_congr rfl fun p _ => by
                      rw [finset_prod_zpow]
                      exact Finset.prod_congr rfl fun j _ => by rw [← zpow_mul, mul_comm]
                _ = ∏ j, ∏ p, t j ^ (e_bas k p * w (σ g p) j) := Finset.prod_comm
                _ = ∏ j, t j ^ (∑ p, e_bas k p * w (σ g p) j) :=
                    Finset.prod_congr rfl fun j _ => by rw [← zpow_sum_eq]
    rw [← hsw i]
    unfold ev
    change ∏ j, t j ^ (∑ k, w i k * u k j) = ∏ k, s k ^ w i k
    calc ∏ j, t j ^ (∑ k, w i k * u k j)
        = ∏ j, ∏ k, t j ^ (w i k * u k j) :=
          Finset.prod_congr rfl fun j _ => by rw [zpow_sum_eq]
      _ = ∏ k, ∏ j, (t j ^ u k j) ^ w i k := by
          rw [Finset.prod_comm]
          exact Finset.prod_congr rfl fun k _ =>
            Finset.prod_congr rfl fun j _ => by rw [mul_comm, zpow_mul]
      _ = ∏ k, (ev t (u k)) ^ w i k := by
          unfold ev; exact Finset.prod_congr rfl fun k _ => (finset_prod_zpow _ _ _).symm
      _ = ∏ k, s k ^ w i k :=
          Finset.prod_congr rfl fun k _ => by rw [hsk k]
  choose α_fun hα_fun using hlin_exists
  have hα_comp : ∀ g₁ g₂ : Γ, (α_fun g₁).comp (α_fun g₂) = α_fun (g₁ * g₂) := by
    intro g₁ g₂
    apply hspan_eq; intro i
    simp only [LinearMap.comp_apply, hα_fun, map_mul, Equiv.Perm.mul_apply]
  have hα_one : α_fun 1 = LinearMap.id := by
    apply hspan_eq; intro i
    simp [hα_fun]
  let α : Γ →* ((Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)) :=
    { toFun := fun g => LinearEquiv.ofLinearMap (α_fun g) (α_fun g⁻¹)
        (by rw [hα_comp, mul_inv_cancel, hα_one])
        (by rw [hα_comp, inv_mul_cancel, hα_one])
      map_one' := LinearEquiv.ext fun x => congrArg (fun f => f x) hα_one
      map_mul' := fun g₁ g₂ => LinearEquiv.ext fun x => congrArg (fun f => f x) (hα_comp g₁ g₂).symm }
  let dualMap : ((Fin r → ℤ) →ₗ[ℤ] (Fin r → ℤ)) → ((Fin r → ℤ) →ₗ[ℤ] (Fin r → ℤ)) :=
    fun f =>
      { toFun := fun y k => pair (f (Pi.single k 1)) y
        map_add' := fun y₁ y₂ => by ext k; exact pair_add_right _ _ _
        map_smul' := fun c y => by ext k; exact pair_smul_right c _ _ }
  have hpair_dual : ∀ (f : (Fin r → ℤ) →ₗ[ℤ] (Fin r → ℤ)) (x y : Fin r → ℤ),
      pair (f x) y = pair x (dualMap f y) := by
    intro f x y
    have hx : x = ∑ k : Fin r, x k • Pi.single k 1 := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx, map_sum]
    simp_rw [map_smul]
    unfold pair
    have heq_sum : (∑ k : Fin r, (∑ i, x i • f (Pi.single i 1)) k * y k) =
        ∑ i : Fin r, x i * pair (f (Pi.single i 1)) y := by
      calc ∑ k, (∑ i, x i • f (Pi.single i 1)) k * y k
          = ∑ k, ∑ i, (x i * f (Pi.single i 1) k) * y k := by
            refine Finset.sum_congr rfl fun k _ => ?_
            simp [Finset.sum_apply, smul_eq_mul, Finset.sum_mul]
        _ = ∑ i, ∑ k, x i * (f (Pi.single i 1) k * y k) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ =>
              Finset.sum_congr rfl fun k _ => mul_assoc _ _ _
        _ = ∑ i, x i * pair (f (Pi.single i 1)) y :=
            Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum]; rfl
    exact heq_sum
  have hdual_comp : ∀ f₁ f₂, dualMap (f₁.comp f₂) = (dualMap f₂).comp (dualMap f₁) := by
    intro f₁ f₂; apply LinearMap.ext; intro y; funext k
    change pair (f₁ (f₂ (Pi.single k 1))) y = pair (f₂ (Pi.single k 1)) (dualMap f₁ y)
    exact hpair_dual f₁ _ _
  have hdual_one : dualMap LinearMap.id = LinearMap.id := by
    apply LinearMap.ext; intro y; funext k; simp [dualMap, pair, Pi.single_apply]
  let β : Γ →* ((Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)) :=
    { toFun := fun g => LinearEquiv.ofLinearMap (dualMap (α g⁻¹).toLinearMap)
        (dualMap (α g).toLinearMap)
        (by
          rw [← hdual_comp]
          have h1 : (α g).toLinearMap.comp (α g⁻¹).toLinearMap = LinearMap.id :=
            LinearMap.ext fun x => by
              change (α g * α g⁻¹) x = x; rw [← map_mul, mul_inv_cancel, map_one]; rfl
          rw [h1, hdual_one])
        (by
          rw [← hdual_comp]
          have h1 : (α g⁻¹).toLinearMap.comp (α g).toLinearMap = LinearMap.id :=
            LinearMap.ext fun x => by
              change (α g⁻¹ * α g) x = x; rw [← map_mul, inv_mul_cancel, map_one]; rfl
          rw [h1, hdual_one])
      map_one' := by
        apply LinearEquiv.ext; intro y; funext k
        change dualMap (α (1 : Γ)⁻¹).toLinearMap y k = y k
        rw [inv_one, map_one]
        exact congrArg (fun f : (Fin r → ℤ) →ₗ[ℤ] (Fin r → ℤ) => f y k) hdual_one
      map_mul' := fun g₁ g₂ => by
        apply LinearEquiv.ext; intro y; funext k
        change dualMap (α (g₁ * g₂)⁻¹).toLinearMap y k =
          (dualMap (α g₁⁻¹).toLinearMap).comp (dualMap (α g₂⁻¹).toLinearMap) y k
        rw [← hdual_comp]
        have : (α (g₁ * g₂)⁻¹).toLinearMap = (α g₂⁻¹).toLinearMap.comp (α g₁⁻¹).toLinearMap := by
          rw [mul_inv_rev, map_mul]; rfl
        rw [this] }
  have hα_w : ∀ g i, α g (w i) = w (σ g i) := hα_fun
  have hpair_eq : ∀ g x y, pair (α g x) (β g y) = pair x y := by
    intro g x y
    change pair (α g x) (dualMap (α g⁻¹).toLinearMap y) = pair x y
    rw [← hpair_dual]
    change pair ((α g⁻¹ * α g) x) y = pair x y
    rw [← map_mul, inv_mul_cancel, map_one]; rfl
  have hpair_w : ∀ g i e, pair (w (σ g i)) (β g e) = pair (w i) e := by
    intro g i e; rw [← hα_w g i, hpair_eq]
  have hker : ∀ g ∈ σ.ker, α g = 1 ∧ β g = 1 := by
    intro g hg
    have hα1 : α g = 1 := by
      apply LinearEquiv.toLinearMap_injective
      apply hspan_eq; intro i
      change α g (w i) = w i
      rw [hα_w, show σ g = 1 from hg]; rfl
    have hβ1 : β g = 1 := by
      apply LinearEquiv.toLinearMap_injective
      apply LinearMap.ext; intro y; funext k
      change pair (α g⁻¹ (Pi.single k 1)) y = y k
      have hαinv : α g⁻¹ = 1 := by rw [map_inv, hα1, inv_one]
      rw [hαinv]; simp [pair, Pi.single_apply]
    exact ⟨hα1, hβ1⟩
  have hD_pres : ∀ g d, d ∈ D → (α g d.1, β g d.2) ∈ D := by
    intro g d hd
    obtain ⟨⟨ha_ne, A, hA_nz, hA_wt, hA_tan⟩, hpair2, s, hsG, hs_conj⟩ :=
      (hroots d.1 d.2).mp hd
    apply (hroots (α g d.1) (β g d.2)).mpr
    refine ⟨⟨fun h0 => ha_ne ((α g).injective (by simpa only [map_zero] using h0)), ?_⟩, ?_, ?_⟩
    · -- Transport tangent vector A along permutation σ g
      let A' : Matrix (Fin n) (Fin n) B := Matrix.of fun i j => A (σ g⁻¹ i) (σ g⁻¹ j)
      refine ⟨A', ?_, ?_, ?_⟩
      · intro h0; apply hA_nz; ext i j
        have := congrFun (congrFun h0 (σ g i)) (σ g j)
        have hi : σ g⁻¹ (σ g i) = i := by
          rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
        have hj : σ g⁻¹ (σ g j) = j := by
          rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
        simpa only [A', Matrix.of_apply, hi, hj, Matrix.zero_apply] using this
      · intro i j hij
        have hwt := hA_wt (σ g⁻¹ i) (σ g⁻¹ j) hij
        have := congrArg (α g) hwt
        rw [map_sub, hα_w, hα_w] at this
        have hi : σ g (σ g⁻¹ i) = i := by
          rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
        have hj : σ g (σ g⁻¹ j) = j := by
          rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
        simpa only [hi, hj] using this
      · intro f hf
        let π : Bool × Fin n × Fin n ≃ Bool × Fin n × Fin n :=
          Equiv.prodCongr (Equiv.refl Bool) (Equiv.prodCongr (σ g⁻¹) (σ g⁻¹))
        let f' : MvPolynomial (Bool × Fin n × Fin n) B := MvPolynomial.rename π f
        have hf' : ∀ x ∈ G, MvPolynomial.eval (coord x.val x.inv) f' = 0 := by
          intro x hx
          obtain ⟨y, hyG, hy, hyi⟩ := hperm_mat g x hx
          have heq : MvPolynomial.eval (coord x.val x.inv) f' =
              MvPolynomial.eval (coord y.val y.inv) f := by
            rw [MvPolynomial.eval_rename]
            refine congrArg (fun φ => MvPolynomial.eval φ f) (funext fun ⟨b, i, j⟩ => ?_)
            cases b
            · simp only [Function.comp_apply, π, Equiv.prodCongr_apply, Equiv.refl_apply,
                Prod.map_apply, coord, Bool.false_eq_true, ite_false]
              have := hyi (σ g⁻¹ i) (σ g⁻¹ j)
              have hi : σ g (σ g⁻¹ i) = i := by
                rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
              have hj : σ g (σ g⁻¹ j) = j := by
                rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
              simpa only [hi, hj] using this.symm
            · simp only [Function.comp_apply, π, Equiv.prodCongr_apply, Equiv.refl_apply,
                Prod.map_apply, coord, ite_true]
              have := hy (σ g⁻¹ i) (σ g⁻¹ j)
              have hi : σ g (σ g⁻¹ i) = i := by
                rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
              have hj : σ g (σ g⁻¹ j) = j := by
                rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
              simpa only [hi, hj] using this.symm
          rw [heq]; exact hf y hyG
        have hres := hA_tan f' hf'
        have heq_ev : MvPolynomial.eval₂ Polynomial.C
            (fun i => Polynomial.C (coord (1 : Matrix (Fin n) (Fin n) B) 1 i) +
              Polynomial.X * Polynomial.C (coord A' (-A') i)) f =
            MvPolynomial.eval₂ Polynomial.C
            (fun i => Polynomial.C (coord (1 : Matrix (Fin n) (Fin n) B) 1 i) +
              Polynomial.X * Polynomial.C (coord A (-A) i)) f' := by
          rw [MvPolynomial.eval₂_rename]
          refine congrArg (fun φ => MvPolynomial.eval₂ Polynomial.C φ f) (funext fun ⟨b, i, j⟩ => ?_)
          cases b
          · simp [π, coord, A', Matrix.one_apply, (σ g⁻¹).injective.eq_iff]
          · simp [π, coord, A', Matrix.one_apply, (σ g⁻¹).injective.eq_iff]
        rw [heq_ev]; exact hres
    · rw [hpair_eq]; exact hpair2
    · -- Transport Weyl reflection s along permutation σ g
      obtain ⟨s', hs'G, hs', hs'i⟩ := hperm_mat g s hsG
      refine ⟨s', hs'G, fun t => ?_⟩
      -- Find t₀ with ev t₀ (w i) = ev t (w (σ g i))
      let t₀ : Fin r → Bˣ := fun k => ev t (α g (Pi.single k 1))
      have hev_t₀ : ∀ x : Fin r → ℤ, ev t₀ x = ev t (α g x) := by
        intro x
        have hx : x = ∑ k : Fin r, x k • Pi.single k 1 := by
          funext j; simp [Finset.sum_apply, Pi.single_apply]
        conv_rhs => rw [hx, map_sum]
        simp_rw [map_smul]
        unfold ev
        calc ∏ k, (∏ j, t j ^ α g (Pi.single k 1) j) ^ x k
            = ∏ k, ∏ j, t j ^ (x k * α g (Pi.single k 1) j) :=
              Finset.prod_congr rfl fun k _ => by
                rw [finset_prod_zpow]
                exact Finset.prod_congr rfl fun j _ => by rw [← zpow_mul, mul_comm]
          _ = ∏ j, ∏ k, t j ^ (x k * α g (Pi.single k 1) j) := Finset.prod_comm
          _ = ∏ j, t j ^ (∑ k, x k * α g (Pi.single k 1) j) :=
              Finset.prod_congr rfl fun j _ => by rw [← zpow_sum_eq]
          _ = ∏ j, t j ^ (∑ k, x k • α g (Pi.single k 1)) j :=
              Finset.prod_congr rfl fun j _ => by simp [Finset.sum_apply, smul_eq_mul]
      have hT₀ := hs_conj t₀
      ext i j
      have hlhs : (s'.val * Tmat w t * s'.inv) i j =
          (s.val * Tmat w t₀ * s.inv) (σ g⁻¹ i) (σ g⁻¹ j) := by
        simp only [Matrix.mul_apply, Tmat, Matrix.diagonal_apply, mul_ite, mul_zero,
          ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        calc ∑ k, s'.val i k * (ev t (w k)).val * s'.inv k j
            = ∑ k, s.val (σ g⁻¹ i) (σ g⁻¹ k) * (ev t (w k)).val *
                s.inv (σ g⁻¹ k) (σ g⁻¹ j) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              have hi : σ g (σ g⁻¹ i) = i := by
                rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
              have hk : σ g (σ g⁻¹ k) = k := by
                rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
              have hj : σ g (σ g⁻¹ j) = j := by
                rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
              have h1 := hs' (σ g⁻¹ i) (σ g⁻¹ k)
              have h2 := hs'i (σ g⁻¹ k) (σ g⁻¹ j)
              rw [hi, hk] at h1; rw [hk, hj] at h2
              rw [h1, h2]
          _ = ∑ k, s.val (σ g⁻¹ i) k * (ev t₀ (w k)).val * s.inv k (σ g⁻¹ j) := by
              rw [← Equiv.sum_comp (σ g)]
              refine Finset.sum_congr rfl fun k _ => ?_
              have hk : σ g⁻¹ (σ g k) = k := by
                rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
              rw [hk, hev_t₀, hα_w]
      rw [hlhs, hT₀, Tmat, Tmat, Matrix.diagonal_apply, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij
        simp only [ite_true]
        congr 1
        have hrefl : ∀ x : Fin r → ℤ,
            ev (fun k => t₀ k / ev t₀ d.1 ^ d.2 k) x =
            ev t₀ (x - pair x d.2 • d.1) := by
          intro x
          rw [ev_sub]; unfold ev
          have hpow : (∏ k, t₀ k ^ (pair x d.2 • d.1) k) =
              (∏ k, t₀ k ^ d.1 k) ^ pair x d.2 := by
            rw [finset_prod_zpow]
            exact Finset.prod_congr rfl fun k _ => by
              rw [Pi.smul_apply, smul_eq_mul, ← zpow_mul, mul_comm]
          rw [hpow]
          have : ∏ k, (t₀ k / (∏ j, t₀ j ^ d.1 j) ^ d.2 k) ^ x k =
              (∏ k, t₀ k ^ x k) / ∏ k, ((∏ j, t₀ j ^ d.1 j) ^ d.2 k) ^ x k := by
            rw [← Finset.prod_div_distrib]
            exact Finset.prod_congr rfl fun k _ => div_zpow _ _ _
          rw [this]
          congr 1
          calc ∏ k, ((∏ j, t₀ j ^ d.1 j) ^ d.2 k) ^ x k
              = ∏ k, (∏ j, t₀ j ^ d.1 j) ^ (d.2 k * x k) :=
                Finset.prod_congr rfl fun k _ => by rw [← zpow_mul]
            _ = (∏ j, t₀ j ^ d.1 j) ^ (∑ k, d.2 k * x k) := by rw [← zpow_sum_eq]
            _ = (∏ j, t₀ j ^ d.1 j) ^ pair x d.2 := by
                congr 1; unfold pair; exact Finset.sum_congr rfl fun k _ => mul_comm _ _
        have hrefl2 : ∀ x : Fin r → ℤ,
            ev (fun k => t k / ev t (α g d.1) ^ β g d.2 k) x =
            ev t (x - pair x (β g d.2) • α g d.1) := by
          intro x
          rw [ev_sub]; unfold ev
          have hpow : (∏ k, t k ^ (pair x (β g d.2) • α g d.1) k) =
              (∏ k, t k ^ α g d.1 k) ^ pair x (β g d.2) := by
            rw [finset_prod_zpow]
            exact Finset.prod_congr rfl fun k _ => by
              rw [Pi.smul_apply, smul_eq_mul, ← zpow_mul, mul_comm]
          rw [hpow]
          have : ∏ k, (t k / (∏ j, t j ^ α g d.1 j) ^ β g d.2 k) ^ x k =
              (∏ k, t k ^ x k) / ∏ k, ((∏ j, t j ^ α g d.1 j) ^ β g d.2 k) ^ x k := by
            rw [← Finset.prod_div_distrib]
            exact Finset.prod_congr rfl fun k _ => div_zpow _ _ _
          rw [this]
          congr 1
          calc ∏ k, ((∏ j, t j ^ α g d.1 j) ^ β g d.2 k) ^ x k
              = ∏ k, (∏ j, t j ^ α g d.1 j) ^ (β g d.2 k * x k) :=
                Finset.prod_congr rfl fun k _ => by rw [← zpow_mul]
            _ = (∏ j, t j ^ α g d.1 j) ^ (∑ k, β g d.2 k * x k) := by rw [← zpow_sum_eq]
            _ = (∏ j, t j ^ α g d.1 j) ^ pair x (β g d.2) := by
                congr 1; unfold pair; exact Finset.sum_congr rfl fun k _ => mul_comm _ _
        rw [hrefl, hrefl2, hev_t₀, map_sub, map_smul, hα_w]
        have hi : σ g (σ g⁻¹ i) = i := by
          rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
        have hpw := hpair_w g (σ g⁻¹ i) d.2
        rw [hi] at hpw
        rw [hi, hpw]
      · simp [hij, (σ g⁻¹).injective.eq_iff]
  exact ⟨α, β, hα_w, hpair_eq, hpair_w, hker, hD_pres⟩

lemma extract_root_datum_axioms {n r : ℕ} {B : Type} [Field B] [IsAlgClosed B]
    (w : Fin n → Fin r → ℤ) (D : Finset ((Fin r → ℤ) × (Fin r → ℤ)))
    (G : Subgroup (Matrix (Fin n) (Fin n) B)ˣ)
    (hmd : Model B G w D) :
    (∀ d ∈ D, pair d.1 d.2 = 2) ∧
    (∀ d ∈ D, ∀ e ∈ D,
      (e.1 - pair e.1 d.2 • d.1, e.2 - pair d.1 e.2 • d.2) ∈ D) ∧
    (∀ d ∈ D, (-d.1, -d.2) ∈ D) ∧
    (∀ d ∈ D, ∀ e ∈ D, (d.1 = e.1 ∨ d.2 = e.2) → d = e) ∧
    (∀ x : Fin r → ℤ,
      x ∈ Submodule.span ℤ ((D.image Prod.fst : Finset (Fin r → ℤ)) : Set (Fin r → ℤ)) →
      (∀ d ∈ D, pair x d.2 = 0) → x = 0) := by
  have hw_span := hmd.2.2.2.1
  have htor := hmd.2.2.2.2.1
  have hroots := hmd.2.2.2.2.2.2
  have hpair2 : ∀ d ∈ D, pair d.1 d.2 = 2 := fun d hd => ((hroots d.1 d.2).mp hd).2.1
  have hrefl_ev : ∀ (a b : Fin r → ℤ) (t : Fin r → Bˣ) (x : Fin r → ℤ),
      ev (fun k => t k / ev t a ^ b k) x = ev t (x - pair x b • a) := by
    intro a b t x
    rw [ev_sub]; unfold ev
    have hpow : (∏ k, t k ^ (pair x b • a) k) = (∏ k, t k ^ a k) ^ pair x b := by
      rw [finset_prod_zpow]
      exact Finset.prod_congr rfl fun k _ => by
        simp only [Pi.smul_apply, smul_eq_mul, ← zpow_mul, mul_comm]
    rw [hpow]
    calc ∏ k, (t k / (∏ j, t j ^ a j) ^ b k) ^ x k
        = (∏ k, t k ^ x k) / ∏ k, ((∏ j, t j ^ a j) ^ b k) ^ x k := by
          rw [← Finset.prod_div_distrib]
          exact Finset.prod_congr rfl fun k _ => div_zpow _ _ _
      _ = (∏ k, t k ^ x k) / (∏ j, t j ^ a j) ^ pair x b := by
          congr 1
          calc ∏ k, ((∏ j, t j ^ a j) ^ b k) ^ x k
              = ∏ k, (∏ j, t j ^ a j) ^ (b k * x k) :=
                Finset.prod_congr rfl fun k _ => by rw [← zpow_mul]
            _ = (∏ j, t j ^ a j) ^ (∑ k, b k * x k) := by rw [← zpow_sum_eq]
            _ = (∏ j, t j ^ a j) ^ pair x b := by
                congr 1; unfold pair; exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  let hrefl_lin : ∀ d ∈ D, (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ) := fun d hd =>
    let f : (Fin r → ℤ) →ₗ[ℤ] (Fin r → ℤ) :=
      { toFun := fun x => x - pair x d.2 • d.1
        map_add' := fun x y => by
          funext j; simp [pair_add_left, add_smul, sub_eq_add_neg]; ring
        map_smul' := fun c x => by
          funext j
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          have : pair (c • x) d.2 = c * pair x d.2 := pair_smul_left c x d.2
          change c * x j - pair (c • x) d.2 * d.1 j = c * (x j - pair x d.2 * d.1 j)
          rw [this]; ring }
    LinearEquiv.ofLinearMap f f
      (LinearMap.ext fun x => funext fun j => by
        change (x - pair x d.2 • d.1) j - pair (x - pair x d.2 • d.1) d.2 * d.1 j = x j
        rw [pair_sub_left, pair_smul_left, hpair2 d hd]; simp; ring)
      (LinearMap.ext fun x => funext fun j => by
        change (x - pair x d.2 • d.1) j - pair (x - pair x d.2 • d.1) d.2 * d.1 j = x j
        rw [pair_sub_left, pair_smul_left, hpair2 d hd]; simp; ring)
  have hrefl_apply : ∀ (d : (Fin r → ℤ) × (Fin r → ℤ)) (hd : d ∈ D) (x : Fin r → ℤ),
      hrefl_lin d hd x = x - pair x d.2 • d.1 := fun _ _ _ => rfl
  have hrefl_invol : ∀ (d : (Fin r → ℤ) × (Fin r → ℤ)) (hd : d ∈ D) (x : Fin r → ℤ),
      hrefl_lin d hd (hrefl_lin d hd x) = x := fun d hd x => by
    rw [hrefl_apply d hd, hrefl_apply d hd, pair_sub_left, pair_smul_left, hpair2 d hd]
    funext j; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hev_lin : ∀ (φ : (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)) (u : Fin r → Bˣ) (x : Fin r → ℤ),
      ev (fun k => ev u (φ (Pi.single k 1))) x = ev u (φ x) := by
    intro φ u x
    have hx : x = ∑ k : Fin r, x k • Pi.single k 1 := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hx, map_sum]
    simp_rw [map_smul]
    unfold ev
    calc ∏ k, (∏ j, u j ^ φ (Pi.single k 1) j) ^ x k
        = ∏ k, ∏ j, u j ^ (x k * φ (Pi.single k 1) j) :=
          Finset.prod_congr rfl fun k _ => by
            rw [finset_prod_zpow]
            exact Finset.prod_congr rfl fun j _ => by rw [← zpow_mul, mul_comm]
      _ = ∏ j, ∏ k, u j ^ (x k * φ (Pi.single k 1) j) := Finset.prod_comm
      _ = ∏ j, u j ^ (∑ k, x k * φ (Pi.single k 1) j) :=
          Finset.prod_congr rfl fun j _ => by rw [← zpow_sum_eq]
      _ = ∏ j, u j ^ (∑ k, x k • φ (Pi.single k 1)) j :=
          Finset.prod_congr rfl fun j _ => by simp [Finset.sum_apply]
  have hnorm_perm : ∀ (g : (Matrix (Fin n) (Fin n) B)ˣ) (φ : (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)),
      (∀ t : Fin r → Bˣ, g.val * Tmat w t * g.inv =
        Tmat w (fun k => ev t (φ (Pi.single k 1)))) →
      ∀ i j, g.val i j ≠ 0 → w j = φ (w i) := by
    intro g φ hconj i j hnz
    apply ev_eq_imp_eq (B := B)
    intro t
    have hmul : g.val * Tmat w t = Tmat w (fun k => ev t (φ (Pi.single k 1))) * g.val := by
      calc g.val * Tmat w t = (g.val * Tmat w t * g.inv) * g.val := by
              rw [mul_assoc, mul_assoc, g.inv_val, mul_one]
        _ = Tmat w (fun k => ev t (φ (Pi.single k 1))) * g.val := by rw [hconj t]
    have hij := congrFun (congrFun hmul i) j
    simp only [Matrix.mul_apply, Tmat, Matrix.diagonal_apply, mul_ite, mul_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hij
    rw [hev_lin φ t] at hij
    exact Units.ext (mul_right_cancel₀ hnz (by rw [mul_comm (ev t (w j)).val, hij]))
  have hrefl_D : ∀ d ∈ D, ∀ e ∈ D,
      (e.1 - pair e.1 d.2 • d.1, e.2 - pair d.1 e.2 • d.2) ∈ D := by
    intro d hd e he
    obtain ⟨_, _, s, hsG, hs_conj⟩ := (hroots d.1 d.2).mp hd
    obtain ⟨⟨he_ne, A, hA_nz, hA_wt, hA_tan⟩, he2, se, hseG, hse_conj⟩ := (hroots e.1 e.2).mp he
    let sd := hrefl_lin d hd
    have hsd_conj : ∀ t : Fin r → Bˣ,
        s.val * Tmat w t * s.inv = Tmat w (fun k => ev t (sd (Pi.single k 1))) := by
      intro t; rw [hs_conj t]; unfold Tmat; congr 1; funext i; congr 1
      rw [hrefl_ev, hev_lin sd t]
      exact congrArg (ev t) (hrefl_apply d hd (w i)).symm
    have hsd_inv_conj : ∀ t : Fin r → Bˣ,
        s.inv * Tmat w t * s.val = Tmat w (fun k => ev t (sd (Pi.single k 1))) := by
      intro t
      let t' : Fin r → Bˣ := fun k => ev t (sd (Pi.single k 1))
      have ht' : ∀ k, ev t' (sd (Pi.single k 1)) = t k := fun k => by
        rw [hev_lin sd t, hrefl_invol d hd, ev_single, zpow_one]
      have h1 := hsd_conj t'
      have h2 : Tmat w (fun k => ev t' (sd (Pi.single k 1))) = Tmat w t := by
        unfold Tmat; congr 1; funext i; congr 1
        change ∏ k, (ev t' (sd (Pi.single k 1))) ^ w i k = ∏ k, t k ^ w i k
        simp_rw [ht']
      rw [h2] at h1
      calc s.inv * Tmat w t * s.val
          = s.inv * (s.val * Tmat w t' * s.inv) * s.val := by rw [h1]
        _ = (s.inv * s.val) * Tmat w t' * (s.inv * s.val) := by simp [mul_assoc]
        _ = Tmat w t' := by rw [s.inv_val, one_mul, mul_one]
    have hperm_s := hnorm_perm s sd hsd_conj
    have hperm_si := hnorm_perm s⁻¹ sd hsd_inv_conj
    let A' : Matrix (Fin n) (Fin n) B := s.val * A * s.inv
    apply (hroots (e.1 - pair e.1 d.2 • d.1) (e.2 - pair d.1 e.2 • d.2)).mpr
    refine ⟨⟨?_, A', ?_, ?_, ?_⟩, ?_, s * se * s⁻¹, G.mul_mem (G.mul_mem hsG hseG) (G.inv_mem hsG), ?_⟩
    · intro h0; apply he_ne
      have := congrArg sd h0
      rw [map_zero] at this
      rw [show e.1 - pair e.1 d.2 • d.1 = sd e.1 from (hrefl_apply d hd e.1).symm,
        hrefl_invol d hd] at this
      exact this
    · intro h0; apply hA_nz
      calc A = s.inv * (s.val * A * s.inv) * s.val := by
              simp [mul_assoc, s.inv_val]
        _ = 0 := by rw [show s.val * A * s.inv = A' from rfl, h0]; simp
    · intro i j hij
      simp only [A', Matrix.mul_apply] at hij
      have hex : ∃ k l : Fin n, s.val i k ≠ 0 ∧ A k l ≠ 0 ∧ s.inv l j ≠ 0 := by
        by_contra hall; push Not at hall; apply hij
        refine Finset.sum_eq_zero fun l _ => ?_
        by_cases hlj : s.inv l j = 0
        · simp [hlj]
        · have : ∑ k, s.val i k * A k l = 0 :=
            Finset.sum_eq_zero fun k _ => by
              by_cases h1 : s.val i k = 0
              · simp [h1]
              · by_cases h2 : A k l = 0
                · simp [h2]
                · exact absurd (hall k l h1 h2) hlj
          simp [this]
      obtain ⟨k, l, hik, hkl, hlj⟩ := hex
      have hwi : w i = sd (w k) := by
        have := hperm_s i k hik
        rw [this, hrefl_invol d hd]
      have hwj : w j = sd (w l) := hperm_si l j hlj
      have hwj' : w j = sd (w l) := hwj
      rw [hwi, hwj', ← map_sub, hA_wt k l hkl, hrefl_apply d hd]
    · intro f hf
      let conjMat : (Matrix (Fin n) (Fin n) B) → (Matrix (Fin n) (Fin n) B) :=
        fun X => s.val * X * s.inv
      let substF : Bool × Fin n × Fin n → MvPolynomial (Bool × Fin n × Fin n) B :=
        fun ⟨b, i, j⟩ =>
          ∑ k : Fin n, ∑ l : Fin n,
            MvPolynomial.C (if b then s.val i k * s.inv l j else s.val i k * s.inv l j) *
            MvPolynomial.X (b, k, l)
      let f' : MvPolynomial (Bool × Fin n × Fin n) B := MvPolynomial.eval₂ MvPolynomial.C substF f
      have hf' : ∀ x ∈ G, MvPolynomial.eval (coord x.val x.inv) f' = 0 := by
        intro x hx
        have heq : MvPolynomial.eval (coord x.val x.inv) f' =
            MvPolynomial.eval (coord (s * x * s⁻¹).val (s * x * s⁻¹).inv) f := by
          rw [MvPolynomial.eval_eval₂]
          have hC : (MvPolynomial.eval (coord x.val x.inv)).comp MvPolynomial.C = RingHom.id B := by
            ext c; simp
          rw [hC]
          refine congrArg (fun φ => MvPolynomial.eval₂ (RingHom.id B) φ f) (funext fun ⟨b, i, j⟩ => ?_)
          cases b
          · simp [substF, coord, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc,
              mul_left_comm, mul_comm, Units.val_mul]
          · simp [substF, coord, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc,
              mul_left_comm, mul_comm, Units.val_mul]
        rw [heq]
        exact hf (s * x * s⁻¹) (G.mul_mem (G.mul_mem hsG hx) (G.inv_mem hsG))
      have hres := hA_tan f' hf'
      have hev2_eq : MvPolynomial.eval₂ Polynomial.C
          (fun i => Polynomial.C (coord (1 : Matrix (Fin n) (Fin n) B) 1 i) +
            Polynomial.X * Polynomial.C (coord A' (-A') i)) f =
          MvPolynomial.eval₂ Polynomial.C
          (fun i => Polynomial.C (coord (1 : Matrix (Fin n) (Fin n) B) 1 i) +
            Polynomial.X * Polynomial.C (coord A (-A) i)) f' := by
        let φ₁ : MvPolynomial (Bool × Fin n × Fin n) B →+* Polynomial B :=
          MvPolynomial.eval₂Hom Polynomial.C
            (fun i => Polynomial.C (coord (1 : Matrix (Fin n) (Fin n) B) 1 i) +
              Polynomial.X * Polynomial.C (coord A (-A) i))
        have hcomp : ∀ p : MvPolynomial (Bool × Fin n × Fin n) B,
            φ₁ (MvPolynomial.eval₂ MvPolynomial.C substF p) =
            MvPolynomial.eval₂ Polynomial.C (fun i => φ₁ (substF i)) p := fun p => by
          induction p using MvPolynomial.induction_on' with
          | add a b ha hb =>
            simp only [MvPolynomial.eval₂_add, map_add, ha, hb]
          | monomial m c =>
            simp only [MvPolynomial.eval₂_monomial, map_mul, φ₁,
              MvPolynomial.eval₂Hom_C, MvPolynomial.coe_eval₂Hom,
              Finsupp.prod, map_prod, map_pow]
        change _ = φ₁ (MvPolynomial.eval₂ MvPolynomial.C substF f)
        rw [hcomp f]
        refine congrArg (fun ψ => MvPolynomial.eval₂ Polynomial.C ψ f) (funext fun ⟨b, i, j⟩ => ?_)
        cases b
        · simp only [substF, map_sum, map_mul, φ₁, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
            Bool.false_eq_true, ite_false, coord, mul_add, Finset.sum_add_distrib]
          congr 1
          · simp only [← map_mul, ← map_sum]
            congr 1
            have := congrFun (congrFun s.val_inv i) j
            simpa [Matrix.mul_apply, Matrix.one_apply, mul_assoc, mul_left_comm, mul_comm] using this.symm
          · have hterm : ∀ k l : Fin n,
                Polynomial.C (s.val i k) * Polynomial.C (s.inv l j) *
                  (Polynomial.X * Polynomial.C ((-A) k l)) =
                Polynomial.X * Polynomial.C (-(s.val i k * A k l * s.inv l j)) := fun k l => by
              rw [Matrix.neg_apply, ← map_mul (Polynomial.C : B →+* Polynomial B)]
              rw [← mul_assoc, mul_comm (Polynomial.C _) Polynomial.X, mul_assoc, ← map_mul]
              congr 2; ring
            simp_rw [hterm, ← Finset.mul_sum, ← map_sum, Finset.sum_neg_distrib]
            congr 2
            change -A' i j = _
            simp only [A', Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc,
              ← Finset.sum_neg_distrib]
        · simp only [substF, map_sum, map_mul, φ₁, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
            ite_true, coord, mul_add, Finset.sum_add_distrib]
          congr 1
          · simp only [← map_mul, ← map_sum]
            congr 1
            have := congrFun (congrFun s.val_inv i) j
            simpa [Matrix.mul_apply, Matrix.one_apply, mul_assoc, mul_left_comm, mul_comm] using this.symm
          · have hterm : ∀ k l : Fin n,
                Polynomial.C (s.val i k) * Polynomial.C (s.inv l j) *
                  (Polynomial.X * Polynomial.C (A k l)) =
                Polynomial.X * Polynomial.C (s.val i k * A k l * s.inv l j) := fun k l => by
              rw [← map_mul (Polynomial.C : B →+* Polynomial B)]
              rw [← mul_assoc, mul_comm (Polynomial.C _) Polynomial.X, mul_assoc, ← map_mul]
              congr 2; ring
            simp_rw [hterm, ← Finset.mul_sum, ← map_sum]
            congr 2
            simp only [A', Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [hev2_eq]; exact hres
    · rw [pair_sub_left, pair_sub_right, pair_sub_right, pair_smul_left, pair_smul_right,
        pair_smul_right, pair_smul_left, hpair2 d hd, he2]
      ring
    · intro t
      have hstep1 : (s * se * s⁻¹).val * Tmat w t * (s * se * s⁻¹).inv =
          s.val * (se.val * (s.inv * Tmat w t * s.val) * se.inv) * s.inv := by
        simp [mul_assoc, Units.val_mul, Units.inv_eq_val_inv]
      rw [hstep1, hsd_inv_conj t, hse_conj, hsd_conj]
      unfold Tmat; congr 1; funext i; congr 1
      rw [hev_lin sd, hrefl_ev, hev_lin sd, hrefl_ev]
      congr 1
      rw [map_sub, map_smul, hrefl_invol d hd]
      have hpair_sd : pair (sd (w i)) e.2 = pair (w i) (e.2 - pair d.1 e.2 • d.2) := by
        rw [hrefl_apply d hd, pair_sub_left, pair_smul_left, pair_sub_right, pair_smul_right]; ring
      rw [hpair_sd, hrefl_apply d hd]
  have hneg_D : ∀ d ∈ D, (-d.1, -d.2) ∈ D := fun d hd => by
    have := hrefl_D d hd d hd
    have h1 : d.1 - pair d.1 d.2 • d.1 = -d.1 := by
      rw [hpair2 d hd]; funext j; simp; ring
    have h2 : d.2 - pair d.1 d.2 • d.2 = -d.2 := by
      rw [hpair2 d hd]; funext j; simp; ring
    rwa [h1, h2] at this
  have huniq_D : ∀ d ∈ D, ∀ e ∈ D, (d.1 = e.1 ∨ d.2 = e.2) → d = e := by
    intro d hd e he hor
    obtain ⟨_, _, sd_g, _, hsd_conj⟩ := (hroots d.1 d.2).mp hd
    obtain ⟨_, _, se_g, _, hse_conj⟩ := (hroots e.1 e.2).mp he
    -- Define the reflection-composition action on X induced by sd_g * se_g⁻¹
    let sd := hrefl_lin d hd
    let se := hrefl_lin e he
    -- Every reflection sd preserves the finite set of weights W = range w!
    have hrefl_mem_W : ∀ (d' : (Fin r → ℤ) × (Fin r → ℤ)) (hd' : d' ∈ D) (i : Fin n),
        ∃ j : Fin n, w j = (hrefl_lin d' hd') (w i) := by
      intro d' hd' i
      obtain ⟨_, _, g', _, hg'_conj⟩ := (hroots d'.1 d'.2).mp hd'
      let s' := hrefl_lin d' hd'
      have hs'_conj : ∀ t : Fin r → Bˣ,
          g'.val * Tmat w t * g'.inv = Tmat w (fun k => ev t (s' (Pi.single k 1))) := by
        intro t; rw [hg'_conj t]; unfold Tmat; congr 1; funext p
        exact congrArg Units.val (by
          rw [hrefl_ev, hev_lin s' t]
          exact congrArg (ev t) (hrefl_apply d' hd' (w p)).symm)
      have hnz_col : ∃ j : Fin n, g'.val j i ≠ 0 := by
        by_contra hall; push Not at hall
        have h1 := congrFun (congrFun g'.inv_val i) i
        simp [Matrix.mul_apply, hall] at h1
      obtain ⟨j, hj⟩ := hnz_col
      exact ⟨j, by have := hnorm_perm g' s' hs'_conj j i hj; rw [this, hrefl_invol d' hd']⟩
    let Wset : Finset (Fin r → ℤ) := Finset.univ.image w
    have hsd_W : ∀ x ∈ Wset, sd x ∈ Wset := by
      intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, hj⟩ := hrefl_mem_W d hd i
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩
    have hse_W : ∀ x ∈ Wset, se x ∈ Wset := by
      intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, hj⟩ := hrefl_mem_W e he i
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩
    let u := sd * se
    have hu_pow_W : ∀ (k : ℕ) (x : Fin r → ℤ), x ∈ Wset → (u ^ k) x ∈ Wset := by
      intro k; induction k with
      | zero => intro x hx; exact hx
      | succ k ih =>
        intro x hx; rw [pow_succ']
        exact hsd_W _ (hse_W _ (ih x hx))
    have hfin_pow : ∀ x ∈ Wset, ∃ k : ℕ, 0 < k ∧ (u ^ k) x = x := by
      intro x hx
      have hnotinj : ¬ Function.Injective (fun m : ℕ => (⟨(u ^ m) x, hu_pow_W m x hx⟩ : ↥Wset)) :=
        fun hi => by haveI := Finite.of_injective _ hi; exact not_finite ℕ
      simp only [Function.Injective, not_forall] at hnotinj
      obtain ⟨m₁, m₂, heq, hne⟩ := hnotinj
      have heq' : (u ^ m₁) x = (u ^ m₂) x := congrArg Subtype.val heq
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨m₂ - m₁, Nat.sub_pos_of_lt hlt, ?_⟩
        apply (u ^ m₁).injective
        rw [← mul_apply_eq_comp, ← pow_add, Nat.add_sub_cancel' hlt.le, heq']
      · refine ⟨m₁ - m₂, Nat.sub_pos_of_lt hgt, ?_⟩
        apply (u ^ m₂).injective
        rw [← mul_apply_eq_comp, ← pow_add, Nat.add_sub_cancel' hgt.le, heq']
    rcases hor with h1 | h2
    · -- d.1 = e.1 = a => u(x) = x + pair x (e.2 - d.2) • a
      have ha_ne : d.1 ≠ 0 := ((hroots d.1 d.2).mp hd).1.1
      have hu_eq : ∀ x : Fin r → ℤ, u x = x + pair x (e.2 - d.2) • d.1 := by
        intro x
        change sd (se x) = _
        have hse_x : se x = x - pair x e.2 • d.1 := by rw [hrefl_apply e he, ← h1]
        rw [hse_x, hrefl_apply d hd, pair_sub_left, pair_smul_left, hpair2 d hd, pair_sub_right x e.2 d.2]
        funext j; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hu_pow : ∀ (k : ℕ) (x : Fin r → ℤ),
          (u ^ k) x = x + ((k : ℤ) * pair x (e.2 - d.2)) • d.1 := by
        intro k; induction k with
        | zero => intro x; simp
        | succ k ih =>
          have h2e : pair d.1 e.2 = 2 := by rw [h1]; exact hpair2 e he
          intro x; rw [pow_succ', mul_apply_eq_comp, ih, hu_eq, pair_add_left,
            pair_smul_left, pair_sub_right d.1 e.2 d.2, hpair2 d hd, h2e]
          funext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
      have hd2_eq : d.2 = e.2 := by
        funext j
        have hzero_w : ∀ i : Fin n, pair (w i) (e.2 - d.2) = 0 := by
          intro i
          obtain ⟨k, hk, heq⟩ := hfin_pow (w i) (Finset.mem_image_of_mem w (Finset.mem_univ i))
          rw [hu_pow] at heq
          have hsm : ((k : ℤ) * pair (w i) (e.2 - d.2)) • d.1 = 0 := by
            have := add_left_cancel (heq.trans (add_zero (w i)).symm); exact this
          have hcoeff : (k : ℤ) * pair (w i) (e.2 - d.2) = 0 := by
            obtain ⟨l, hl⟩ := Function.ne_iff.mp ha_ne
            have := congrFun hsm l
            simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at this
            exact mul_eq_zero.mpr (this.resolve_right hl)
          exact (mul_eq_zero.mp hcoeff).resolve_left (Int.natCast_ne_zero.mpr hk.ne')
        obtain ⟨c, hc⟩ := hw_span (Pi.single j 1)
        have hsing : Pi.single j 1 = ∑ i, c i • w i := by
          funext l; simp [hc l, Finset.sum_apply, smul_eq_mul]
        have hsum0 : pair (Pi.single j 1) (e.2 - d.2) = 0 := by
          rw [hsing]; unfold pair
          calc ∑ l, (∑ i, c i • w i) l * (e.2 - d.2) l
              = ∑ i, c i * pair (w i) (e.2 - d.2) := by
                simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun i _ => by
                  unfold pair; rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun l _ => mul_assoc _ _ _
            _ = 0 := by simp [hzero_w]
        exact (sub_eq_zero.mp (by simpa [pair, Pi.single_apply] using hsum0)).symm
      exact Prod.ext h1 hd2_eq
    · -- d.2 = e.2 = b => u(x) = x + pair x b • (d.1 - e.1)
      have hu_eq : ∀ x : Fin r → ℤ, u x = x + pair x d.2 • (d.1 - e.1) := by
        intro x
        change sd (se x) = _
        have hse_x : se x = x - pair x d.2 • e.1 := by rw [hrefl_apply e he, ← h2]
        rw [hse_x, hrefl_apply d hd, pair_sub_left, pair_smul_left, h2, hpair2 e he]
        funext j; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hu_pow : ∀ (k : ℕ) (x : Fin r → ℤ),
          (u ^ k) x = x + ((k : ℤ) * pair x d.2) • (d.1 - e.1) := by
        intro k; induction k with
        | zero => intro x; simp
        | succ k ih =>
          intro x; rw [pow_succ', mul_apply_eq_comp, ih, hu_eq, pair_add_left,
            pair_smul_left, pair_sub_left, hpair2 d hd, h2, hpair2 e he]
          funext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
      have hpair_eq0 : ∀ i : Fin n, pair (w i) d.2 • (d.1 - e.1) = 0 := by
        intro i
        obtain ⟨k, hk, heq⟩ := hfin_pow (w i) (Finset.mem_image_of_mem w (Finset.mem_univ i))
        rw [hu_pow] at heq
        have hsm : ((k : ℤ) * pair (w i) d.2) • (d.1 - e.1) = 0 := by
          exact add_left_cancel (heq.trans (add_zero (w i)).symm)
        funext j
        have := congrFun hsm j
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at this
        change pair (w i) d.2 * (d.1 - e.1) j = 0
        rcases this with (hk0 | hp0) | he0
        · exact absurd hk0 (by exact_mod_cast hk.ne')
        · rw [hp0, zero_mul]
        · rw [he0, mul_zero]
      obtain ⟨c, hc⟩ := hw_span d.1
      have hsing : d.1 = ∑ i, c i • w i := by
        funext l; simp [hc l, Finset.sum_apply]
      have hsm2 : (2 : ℤ) • (d.1 - e.1) = 0 := by
        conv_lhs => rw [← hpair2 d hd, hsing]
        funext j
        have hlin : pair (∑ i, c i • w i) d.2 * (d.1 - e.1) j =
            ∑ i, c i * (pair (w i) d.2 * (d.1 - e.1) j) := by
          unfold pair
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun l _ => by ring
        simpa only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ← hsing,
          show ∀ i, pair (w i) d.2 * (d.1 - e.1) j = 0 from fun i => congrFun (hpair_eq0 i) j,
          mul_zero, Finset.sum_const_zero] using hlin
      have hd1_eq : d.1 = e.1 := by
        funext j
        have := congrFun hsm2 j; simp at this; linarith
      exact Prod.ext hd1_eq h2
  -- Orthogonality nondegeneracy on span_ℤ(D.fst) using finite Weyl group W_grp
  have horth_zero : ∀ x : Fin r → ℤ,
      x ∈ Submodule.span ℤ ((D.image Prod.fst : Finset (Fin r → ℤ)) : Set (Fin r → ℤ)) →
      (∀ d ∈ D, pair x d.2 = 0) → x = 0 := by
    let gens : Set ((Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)) :=
      {φ | ∃ d, ∃ hd : d ∈ D, φ = hrefl_lin d hd}
    let Wgrp : Subgroup ((Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)) := Subgroup.closure gens
    let Wset : Finset (Fin r → ℤ) := Finset.univ.image w
    have hgen_W : ∀ φ ∈ gens, ∀ x ∈ Wset, φ x ∈ Wset := by
      rintro φ ⟨d, hd, rfl⟩ x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨_, _, g', _, hg'_conj⟩ := (hroots d.1 d.2).mp hd
      let s' := hrefl_lin d hd
      have hs'_conj : ∀ t : Fin r → Bˣ,
          g'.val * Tmat w t * g'.inv = Tmat w (fun k => ev t (s' (Pi.single k 1))) := by
        intro t; rw [hg'_conj t]; unfold Tmat; congr 1; funext p
        exact congrArg Units.val (by
          rw [hrefl_ev, hev_lin s' t]
          exact congrArg (ev t) (hrefl_apply d hd (w p)).symm)
      have hnz : ∃ j : Fin n, g'.val j i ≠ 0 := by
        by_contra hall; push Not at hall
        have h1 := congrFun (congrFun g'.inv_val i) i
        simp [Matrix.mul_apply, hall] at h1
      obtain ⟨j, hj⟩ := hnz
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, by
        have := hnorm_perm g' s' hs'_conj j i hj; rw [this, hrefl_invol d hd]⟩
    have hW_mem : ∀ φ ∈ Wgrp, ∀ x ∈ Wset, φ x ∈ Wset := by
      intro φ hφ
      induction hφ using Subgroup.closure_induction with
      | mem ψ hψ => exact hgen_W ψ hψ
      | one => intro x hx; exact hx
      | mul _ _ _ _ h1 h2 => intro x hx; exact h1 _ (h2 x hx)
      | inv ψ _ hψ =>
        intro x hx
        have : Function.Bijective (fun y : ↥Wset => (⟨ψ y.val, hψ y.val y.property⟩ : ↥Wset)) :=
          (Finite.injective_iff_bijective.mp fun y₁ y₂ h =>
            Subtype.ext (ψ.injective (congrArg Subtype.val h)))
        obtain ⟨y, hy⟩ := this.2 ⟨x, hx⟩
        have he : ψ y.val = x := congrArg Subtype.val hy
        rw [← he]; change (ψ⁻¹ * ψ) y.val ∈ Wset; rw [inv_mul_cancel]; exact y.property
    have : Finite ↥Wgrp := by
      have hinj : Function.Injective (fun φ : ↥Wgrp => fun i : Fin n =>
          (⟨φ.val (w i), hW_mem φ.val φ.property (w i) (Finset.mem_image_of_mem w (Finset.mem_univ i))⟩ : ↥Wset)) := by
        intro φ₁ φ₂ heq
        apply Subtype.ext; apply LinearEquiv.ext; intro x
        obtain ⟨c, hc⟩ := hw_span x
        have hx : x = ∑ i, c i • w i := by
          funext j; simp [hc j, Finset.sum_apply, smul_eq_mul]
        rw [hx, map_sum, map_sum]
        exact Finset.sum_congr rfl fun i _ => by
          rw [map_smul, map_smul]
          have := congrArg Subtype.val (congrFun heq i)
          exact congrArg (c i • ·) this
      exact Finite.of_injective _ hinj
    let : Fintype ↥Wgrp := Fintype.ofFinite _
    let ip : (Fin r → ℤ) → (Fin r → ℤ) → ℤ :=
      fun u v => ∑ g : ↥Wgrp, pair (g.val u) (g.val v)
    have hip_comm : ∀ u v, ip u v = ip v u := fun u v =>
      Finset.sum_congr rfl fun g _ => pair_comm _ _
    have hip_add_l : ∀ u₁ u₂ v, ip (u₁ + u₂) v = ip u₁ v + ip u₂ v := fun u₁ u₂ v => by
      simp [ip, map_add, pair_add_left, Finset.sum_add_distrib]
    have hip_smul_l : ∀ c u v, ip (c • u) v = c * ip u v := fun c u v => by
      simp only [ip, map_smul, pair_smul_left, Finset.mul_sum]
    have hip_inv : ∀ g₀ : ↥Wgrp, ∀ u v, ip (g₀.val u) (g₀.val v) = ip u v := by
      intro g₀ u v
      exact Finset.sum_bij (fun g _ => g * g₀) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => mul_right_cancel h)
        (fun g _ => ⟨g * g₀⁻¹, Finset.mem_univ _, inv_mul_cancel_right _ _⟩)
        (fun _ _ => rfl)
    have hip_pos : ∀ u : Fin r → ℤ, u ≠ 0 → 0 < ip u u := by
      intro u hu
      have hnn : ∀ g : ↥Wgrp, 0 ≤ pair (g.val u) (g.val u) := fun g =>
        Finset.sum_nonneg fun j _ => mul_self_nonneg _
      have h1 : 0 < pair u u := by
        obtain ⟨j, hj⟩ := Function.ne_iff.mp hu
        exact lt_of_lt_of_le (mul_self_pos.mpr hj)
          (Finset.single_le_sum (f := fun l => u l * u l) (fun l _ => mul_self_nonneg _) (Finset.mem_univ j))
      exact lt_of_lt_of_le h1 (Finset.single_le_sum (fun g _ => hnn g) (Finset.mem_univ 1))
    intro x hx horth
    have hdx : ∀ d ∈ D, ip d.1 x = 0 := by
      intro d hd
      let g₀ : ↥Wgrp := ⟨hrefl_lin d hd, Subgroup.subset_closure ⟨d, hd, rfl⟩⟩
      have h1 := hip_inv g₀ d.1 x
      have hsd1 : g₀.val d.1 = -d.1 := by
        funext j; change (d.1 - pair d.1 d.2 • d.1) j = -d.1 j
        rw [hpair2 d hd]; simp; ring
      have hsdx : g₀.val x = x := by
        funext j; change (x - pair x d.2 • d.1) j = x j
        rw [horth d hd]; simp
      rw [hsd1, hsdx, show -d.1 = (-1 : ℤ) • d.1 by simp, hip_smul_l] at h1
      linarith
    have hip_yx : ∀ y, y ∈ Submodule.span ℤ ((D.image Prod.fst : Finset (Fin r → ℤ)) : Set (Fin r → ℤ)) →
        ip y x = 0 := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem z hz =>
        simp only [Finset.mem_coe, Finset.mem_image] at hz
        obtain ⟨d, hd, rfl⟩ := hz
        exact hdx d hd
      | zero => simp [ip, pair]
      | add y z _ _ hy hz => rw [hip_add_l, hy, hz, add_zero]
      | smul c y _ hy => rw [hip_smul_l, hy, mul_zero]
    by_contra hne
    exact (hip_pos x hne).ne' (hip_yx x hx)
  exact ⟨hpair2, hrefl_D, hneg_D, huniq_D, horth_zero⟩
private def Bform {r : ℕ} (D : Finset ((Fin r → ℤ) × (Fin r → ℤ))) (x y : Fin r → ℤ) : ℤ :=
  ∑ d ∈ D, pair x d.2 * pair y d.2

private lemma Bform_comm {r : ℕ} (D : Finset ((Fin r → ℤ) × (Fin r → ℤ))) (x y : Fin r → ℤ) :
    Bform D x y = Bform D y x :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

private lemma Bform_add_l {r : ℕ} (D : Finset ((Fin r → ℤ) × (Fin r → ℤ))) (x y z : Fin r → ℤ) :
    Bform D (x + y) z = Bform D x z + Bform D y z := by
  simp [Bform, pair_add_left, add_mul, Finset.sum_add_distrib]

private lemma Bform_smul_l {r : ℕ} (D : Finset ((Fin r → ℤ) × (Fin r → ℤ))) (c : ℤ) (x y : Fin r → ℤ) :
    Bform D (c • x) y = c * Bform D x y := by
  simp only [Bform, pair_smul_left, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _

private lemma Bform_nn {r : ℕ} (D : Finset ((Fin r → ℤ) × (Fin r → ℤ))) (x : Fin r → ℤ) :
    0 ≤ Bform D x x :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private lemma Bform_pos_of_mem {r : ℕ} (D : Finset ((Fin r → ℤ) × (Fin r → ℤ)))
    (hD_pair : ∀ d ∈ D, pair d.1 d.2 = 2) {d : (Fin r → ℤ) × (Fin r → ℤ)} (hd : d ∈ D) :
    0 < Bform D d.1 d.1 := by
  unfold Bform
  have hsplit : ∑ e ∈ D, pair d.1 e.2 * pair d.1 e.2 =
      (∑ e ∈ D.erase d, pair d.1 e.2 * pair d.1 e.2) + pair d.1 d.2 * pair d.1 d.2 :=
    (Finset.sum_erase_add D (fun e => pair d.1 e.2 * pair d.1 e.2) hd).symm
  have hrest : 0 ≤ ∑ e ∈ D.erase d, pair d.1 e.2 * pair d.1 e.2 :=
    Finset.sum_nonneg fun e _ => mul_self_nonneg (pair d.1 e.2)
  have hself : pair d.1 d.2 * pair d.1 d.2 = 4 := by rw [hD_pair d hd]; norm_num
  omega

private lemma Bform_refl_inv {r : ℕ} (D : Finset ((Fin r → ℤ) × (Fin r → ℤ)))
    (hD_pair : ∀ d ∈ D, pair d.1 d.2 = 2)
    (hD_refl : ∀ d ∈ D, ∀ e ∈ D,
      (e.1 - pair e.1 d.2 • d.1, e.2 - pair d.1 e.2 • d.2) ∈ D)
    {d : (Fin r → ℤ) × (Fin r → ℤ)} (hd : d ∈ D) (x y : Fin r → ℤ) :
    Bform D (x - pair x d.2 • d.1) (y - pair y d.2 • d.1) = Bform D x y := by
  let ref : (Fin r → ℤ) × (Fin r → ℤ) → (Fin r → ℤ) × (Fin r → ℤ) :=
    fun e => (e.1 - pair e.1 d.2 • d.1, e.2 - pair d.1 e.2 • d.2)
  have hinv : ∀ e, ref (ref e) = e := by
    intro e; apply Prod.ext <;> funext i
    · simp only [ref, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        pair_sub_left, pair_smul_left, hD_pair d hd]; ring
    · simp only [ref, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        pair_sub_right, pair_smul_right, hD_pair d hd]; ring
  have hpair_ref : ∀ z e, pair (z - pair z d.2 • d.1) e.2 = pair z (ref e).2 := by
    intro z e
    simp only [ref, pair_sub_left, pair_sub_right, pair_smul_left, pair_smul_right]
    ring
  unfold Bform
  rw [show ∑ e ∈ D, pair (x - pair x d.2 • d.1) e.2 * pair (y - pair y d.2 • d.1) e.2 =
      ∑ e ∈ D, pair x (ref e).2 * pair y (ref e).2 from
    Finset.sum_congr rfl fun e _ => by rw [hpair_ref, hpair_ref]]
  exact Finset.sum_bij (fun e _ => ref e) (fun e he => hD_refl d hd e he)
    (fun e₁ _ e₂ _ h => by have := congrArg ref h; rwa [hinv, hinv] at this)
    (fun e he => ⟨ref e, hD_refl d hd e he, hinv e⟩)
    (fun _ _ => rfl)

private lemma Bform_eq_pair {r : ℕ} (D : Finset ((Fin r → ℤ) × (Fin r → ℤ)))
    (hD_pair : ∀ d ∈ D, pair d.1 d.2 = 2)
    (hD_refl : ∀ d ∈ D, ∀ e ∈ D,
      (e.1 - pair e.1 d.2 • d.1, e.2 - pair d.1 e.2 • d.2) ∈ D)
    {d : (Fin r → ℤ) × (Fin r → ℤ)} (hd : d ∈ D) (x : Fin r → ℤ) :
    2 * Bform D x d.1 = pair x d.2 * Bform D d.1 d.1 := by
  have h1 := Bform_refl_inv D hD_pair hD_refl hd x d.1
  have hsd : d.1 - pair d.1 d.2 • d.1 = -d.1 := by
    rw [hD_pair d hd]; funext i; simp; ring
  rw [hsd] at h1
  have hlin : Bform D (x - pair x d.2 • d.1) (-d.1) =
      -(Bform D x d.1 - pair x d.2 * Bform D d.1 d.1) := by
    rw [sub_eq_add_neg, Bform_add_l, Bform_comm D _ (-d.1), Bform_comm D _ (-d.1),
      show -d.1 = (-1 : ℤ) • d.1 by simp, Bform_smul_l, Bform_smul_l,
      Bform_comm D d.1 x, show -(pair x d.2 • d.1) = (-pair x d.2) • d.1 by simp [neg_smul],
      Bform_comm D d.1 ((-pair x d.2) • d.1), Bform_smul_l]
    ring
  rw [hlin] at h1; linarith

private lemma simple_roots_nonpos {r : ℕ}
    (D : Finset ((Fin r → ℤ) × (Fin r → ℤ)))
    (h : Fin r → ℤ)
    (hD_pair : ∀ d ∈ D, pair d.1 d.2 = 2)
    (hD_refl : ∀ d ∈ D, ∀ e ∈ D,
      (e.1 - pair e.1 d.2 • d.1, e.2 - pair d.1 e.2 • d.2) ∈ D)
    (hD_uniq : ∀ d ∈ D, ∀ e ∈ D, (d.1 = e.1 ∨ d.2 = e.2) → d = e)
    (hD_neg : ∀ d ∈ D, (-d.1, -d.2) ∈ D)
    (hD_orth_zero : ∀ x : Fin r → ℤ,
      x ∈ Submodule.span ℤ ((D.image Prod.fst : Finset (Fin r → ℤ)) : Set (Fin r → ℤ)) →
      (∀ d ∈ D, pair x d.2 = 0) → x = 0)
    (hreg : ∀ d ∈ D, pair d.1 h ≠ 0)
    (pos simp : Finset ((Fin r → ℤ) × (Fin r → ℤ)))
    (hpos_def : ∀ d, d ∈ pos ↔ d ∈ D ∧ 0 < pair d.1 h)
    (hsimp_iff : ∀ d, d ∈ simp ↔ d ∈ pos ∧ ∀ a ∈ pos, ∀ b ∈ pos, d.1 ≠ a.1 + b.1) :
    ∀ a ∈ simp, ∀ b ∈ simp, a ≠ b → pair a.1 b.2 ≤ 0 := by
  let Bform := V4LRU.RootData.Bform D
  have hB_comm : ∀ x y, Bform x y = Bform y x := Bform_comm D
  have hB_add_l : ∀ x y z, Bform (x + y) z = Bform x z + Bform y z := Bform_add_l D
  have hB_smul_l : ∀ c x y, Bform (c • x) y = c * Bform x y := Bform_smul_l D
  have hB_nn : ∀ x, 0 ≤ Bform x x := Bform_nn D
  have hB_pos_of_mem : ∀ d ∈ D, 0 < Bform d.1 d.1 := fun _ hd => Bform_pos_of_mem D hD_pair hd
  have hB_eq_pair : ∀ d ∈ D, ∀ x, 2 * Bform x d.1 = pair x d.2 * Bform d.1 d.1 :=
    fun _ hd x => Bform_eq_pair D hD_pair hD_refl hd x
  -- Simple roots have pairwise nonpositive pairing
  have hsimp_nonpos : ∀ a ∈ simp, ∀ b ∈ simp, a ≠ b → pair a.1 b.2 ≤ 0 := by
    intro a ha b hb hne
    by_contra hpos_ab
    push Not at hpos_ab
    have haD := ((hpos_def a).mp ((hsimp_iff a).mp ha).1).1
    have hbD := ((hpos_def b).mp ((hsimp_iff b).mp hb).1).1
    have hr := hD_refl b hbD a haD
    set c := pair a.1 b.2
    -- Consider root r = a - c • b; by induction on c, a - b is a root!
    have hstep : ∃ e ∈ D, e.1 = a.1 - b.1 := by
      -- Since pair a.1 b.2 > 0, check c = 1 vs c ≥ 2 via Bform Cauchy-Schwarz
      have hB_ab : 2 * Bform a.1 b.1 = c * Bform b.1 b.1 := hB_eq_pair b hbD a.1
      have hB_ba : 2 * Bform b.1 a.1 = pair b.1 a.2 * Bform a.1 a.1 := hB_eq_pair a haD b.1
      have hpos_ba : 0 < pair b.1 a.2 := by
        have hba : 0 < Bform b.1 a.1 := by
          rw [hB_comm]; have := hB_pos_of_mem b hbD; nlinarith
        have := hB_pos_of_mem a haD; nlinarith
      -- Product c * pair b.1 a.2 ≤ 3 (since a ≠ b -> a.1 ≠ b.1, so B(a,a)B(b,b) - B(a,b)^2 > 0)
      have hcs : c * pair b.1 a.2 < 4 := by
        have hlin : 0 ≤ Bform (Bform b.1 b.1 • a.1 - Bform a.1 b.1 • b.1)
            (Bform b.1 b.1 • a.1 - Bform a.1 b.1 • b.1) := hB_nn _
        have hB_add_r : ∀ x y z, Bform x (y + z) = Bform x y + Bform x z := fun x y z => by
          rw [hB_comm, hB_add_l, hB_comm y, hB_comm z]
        have hB_smul_r : ∀ k x y, Bform x (k • y) = k * Bform x y := fun k x y => by
          rw [hB_comm, hB_smul_l, hB_comm]
        have hexp : Bform (Bform b.1 b.1 • a.1 - Bform a.1 b.1 • b.1)
            (Bform b.1 b.1 • a.1 - Bform a.1 b.1 • b.1) =
            Bform b.1 b.1 * (Bform a.1 a.1 * Bform b.1 b.1 - Bform a.1 b.1 * Bform a.1 b.1) := by
          simp only [sub_eq_add_neg, ← neg_smul, hB_add_l, hB_add_r, hB_smul_l, hB_smul_r,
            hB_comm b.1 a.1]
          ring
        have hBa := hB_pos_of_mem a haD
        have hBb := hB_pos_of_mem b hbD
        have hle4 : c * pair b.1 a.2 ≤ 4 := by
          have hdet : 0 ≤ Bform a.1 a.1 * Bform b.1 b.1 - Bform a.1 b.1 * Bform a.1 b.1 := by
            rw [hexp] at hlin; nlinarith
          have hprod : 4 * (Bform a.1 b.1 * Bform a.1 b.1) =
              (c * pair b.1 a.2) * (Bform a.1 a.1 * Bform b.1 b.1) := by
            calc 4 * (Bform a.1 b.1 * Bform a.1 b.1)
                = (2 * Bform a.1 b.1) * (2 * Bform b.1 a.1) := by rw [hB_comm b.1 a.1]; ring
              _ = (2 * Bform a.1 b.1) * (pair b.1 a.2 * Bform a.1 a.1) := by rw [hB_ba]
              _ = (c * Bform b.1 b.1) * (pair b.1 a.2 * Bform a.1 a.1) := by rw [hB_ab]
              _ = (c * pair b.1 a.2) * (Bform a.1 a.1 * Bform b.1 b.1) := by ring
          nlinarith [mul_pos hBa hBb]
        by_contra hge4
        have heq4 : c * pair b.1 a.2 = 4 := by omega
        have heq_det : Bform a.1 a.1 * Bform b.1 b.1 = Bform a.1 b.1 * Bform a.1 b.1 := by
          have hprod : 4 * (Bform a.1 b.1 * Bform a.1 b.1) =
              4 * (Bform a.1 a.1 * Bform b.1 b.1) := by
            calc 4 * (Bform a.1 b.1 * Bform a.1 b.1)
                = (2 * Bform a.1 b.1) * (2 * Bform b.1 a.1) := by rw [hB_comm b.1 a.1]; ring
              _ = (c * Bform b.1 b.1) * (pair b.1 a.2 * Bform a.1 a.1) := by rw [hB_ab, hB_ba]
              _ = (c * pair b.1 a.2) * (Bform a.1 a.1 * Bform b.1 b.1) := by ring
              _ = 4 * (Bform a.1 a.1 * Bform b.1 b.1) := by rw [heq4]
          linarith
        have hzero : Bform (Bform b.1 b.1 • a.1 - Bform a.1 b.1 • b.1)
            (Bform b.1 b.1 • a.1 - Bform a.1 b.1 • b.1) = 0 := by
          rw [hexp, heq_det, sub_self, mul_zero]
        have hpar : ∀ e ∈ D, pair (Bform b.1 b.1 • a.1 - Bform a.1 b.1 • b.1) e.2 = 0 := by
          intro e he
          have hle := Finset.single_le_sum (f := fun x =>
            pair (Bform b.1 b.1 • a.1 - Bform a.1 b.1 • b.1) x.2 ^ 2)
            (fun x _ => sq_nonneg _) he
          have hsq : ∑ x ∈ D, pair (Bform b.1 b.1 • a.1 - Bform a.1 b.1 • b.1) x.2 ^ 2 = 0 := by
            simpa only [Bform, V4LRU.RootData.Bform, sq] using hzero
          rw [hsq] at hle
          exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
        have hpair_eq_vec : ∀ e ∈ D,
            Bform b.1 b.1 * pair a.1 e.2 = Bform a.1 b.1 * pair b.1 e.2 := by
          intro e he
          have := hpar e he
          rw [pair_sub_left, pair_smul_left, pair_smul_left] at this
          linarith
        -- Then Bform b.1 b.1 • a.1 - Bform a.1 b.1 • b.1 has pairing 0 with all D,
        -- hence a.1 and b.1 are proportional, contradicting a.1 ≠ b.1 & positivity!
        have hp_a := hpair_eq_vec a haD
        have hp_b := hpair_eq_vec b hbD
        rw [hD_pair a haD] at hp_a
        rw [hD_pair b hbD] at hp_b
        have hpa_pos : 0 < pair a.1 h := ((hpos_def a).mp ((hsimp_iff a).mp ha).1).2
        have hpb_pos : 0 < pair b.1 h := ((hpos_def b).mp ((hsimp_iff b).mp hb).1).2
        -- Check c = 1,2,4:
        have hcases : (c = 1 ∧ pair b.1 a.2 = 4) ∨ (c = 2 ∧ pair b.1 a.2 = 2) ∨
            (c = 4 ∧ pair b.1 a.2 = 1) := by
          have hc_le : c ≤ 4 := by nlinarith
          interval_cases c <;> omega
        rcases hcases with ⟨hc1, hba4⟩ | ⟨hc2, hba2⟩ | ⟨hc4, hba1⟩
        · have hB_eq : 2 * Bform a.1 b.1 = Bform b.1 b.1 := by rw [hc1, one_mul] at hB_ab; exact hB_ab
          have hsub0 : ∀ e ∈ D, pair (b.1 - (2 : ℤ) • a.1) e.2 = 0 := by
            intro e he; rw [pair_sub_left, pair_smul_left]
            have hpe := hpair_eq_vec e he
            rw [show Bform b.1 b.1 = 2 * Bform a.1 b.1 from hB_eq.symm] at hpe
            have hB_nz : Bform a.1 b.1 ≠ 0 := by linarith
            have : Bform a.1 b.1 * (2 * pair a.1 e.2 - pair b.1 e.2) = 0 := by linarith
            linarith [(mul_eq_zero.mp this).resolve_left hB_nz]
          have hmem : b.1 - (2 : ℤ) • a.1 ∈
              Submodule.span ℤ ((D.image Prod.fst : Finset (Fin r → ℤ)) : Set (Fin r → ℤ)) :=
            Submodule.sub_mem _
              (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hbD)))
              (Submodule.smul_mem _ _
                (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ haD))))
          have hb2a : b.1 = a.1 + a.1 := by
            have := sub_eq_zero.mp (hD_orth_zero _ hmem hsub0)
            rw [this]; funext j; simp; ring
          exact absurd hb2a (((hsimp_iff b).mp hb).2 a ((hsimp_iff a).mp ha).1
            a ((hsimp_iff a).mp ha).1)
        · have hB_eq : Bform a.1 b.1 = Bform b.1 b.1 := by rw [hc2] at hB_ab; linarith
          have hsub0 : ∀ e ∈ D, pair (a.1 - b.1) e.2 = 0 := by
            intro e he; rw [pair_sub_left]
            have hpe := hpair_eq_vec e he; rw [hB_eq] at hpe
            have : Bform b.1 b.1 * (pair a.1 e.2 - pair b.1 e.2) = 0 := by linarith
            exact (mul_eq_zero.mp this).resolve_left hBb.ne'
          have hmem : a.1 - b.1 ∈
              Submodule.span ℤ ((D.image Prod.fst : Finset (Fin r → ℤ)) : Set (Fin r → ℤ)) :=
            Submodule.sub_mem _
              (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ haD)))
              (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hbD)))
          have hab : a.1 = b.1 := sub_eq_zero.mp (hD_orth_zero _ hmem hsub0)
          exact absurd (hD_uniq a haD b hbD (Or.inl hab)) hne
        · have hB_eq : 2 * Bform a.1 b.1 = Bform a.1 a.1 := by
            rw [hB_comm b.1 a.1, hba1, one_mul] at hB_ba; exact hB_ba
          have hsub0 : ∀ e ∈ D, pair (a.1 - (2 : ℤ) • b.1) e.2 = 0 := by
            intro e he; rw [pair_sub_left, pair_smul_left]
            have hpe := hpair_eq_vec e he
            rw [hc4] at hB_ab
            rw [show 2 * Bform a.1 b.1 = 4 * Bform b.1 b.1 from hB_ab] at hB_eq
            have hB_ab_eq : Bform a.1 b.1 = 2 * Bform b.1 b.1 := by linarith
            rw [hB_ab_eq] at hpe
            have : Bform b.1 b.1 * (pair a.1 e.2 - 2 * pair b.1 e.2) = 0 := by linarith
            exact (mul_eq_zero.mp this).resolve_left hBb.ne'
          have hmem : a.1 - (2 : ℤ) • b.1 ∈
              Submodule.span ℤ ((D.image Prod.fst : Finset (Fin r → ℤ)) : Set (Fin r → ℤ)) :=
            Submodule.sub_mem _
              (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ haD)))
              (Submodule.smul_mem _ _
                (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hbD))))
          have ha2b : a.1 = b.1 + b.1 := by
            have := sub_eq_zero.mp (hD_orth_zero _ hmem hsub0)
            rw [this]; funext j; simp; ring
          exact absurd ha2b (((hsimp_iff a).mp ha).2 b ((hsimp_iff b).mp hb).1
            b ((hsimp_iff b).mp hb).1)
      have hc_le : c ≤ 3 := by nlinarith
      interval_cases c
      · exact ⟨_, hr, by simp⟩
      · -- c = 2, pair b.1 a.2 = 1 -> s_a(b) = b - a ∈ D -> -(b - a) = a - b ∈ D!
        have hba1 : pair b.1 a.2 = 1 := by omega
        have hrm := hD_refl a haD b hbD
        have hneg := hD_neg _ hrm
        exact ⟨_, hneg, by simp [hba1]⟩
      · -- c = 3, pair b.1 a.2 = 1 -> s_a(b) = b - a ∈ D -> a - b ∈ D!
        have hba1 : pair b.1 a.2 = 1 := by omega
        have hrm := hD_refl a haD b hbD
        have hneg := hD_neg _ hrm
        exact ⟨_, hneg, by simp [hba1]⟩
    obtain ⟨e, heD, he1⟩ := hstep
    have he_nz := hreg e heD
    rcases lt_or_gt_of_ne he_nz with hlt | hgt
    · -- e.1 = a.1 - b.1 has pair < 0, so -e ∈ pos and b.1 = a.1 + (-e).1
      have hne_pos : (-e.1, -e.2) ∈ pos :=
        (hpos_def _).mpr ⟨hD_neg e heD, by rw [pair_neg_left]; omega⟩
      exact ((hsimp_iff b).mp hb).2 a ((hsimp_iff a).mp ha).1 _ hne_pos
        (by dsimp only; rw [he1]; abel)
    · -- e ∈ pos and a.1 = e.1 + b.1
      have he_pos : e ∈ pos := (hpos_def e).mpr ⟨heD, hgt⟩
      exact ((hsimp_iff a).mp ha).2 e he_pos b ((hsimp_iff b).mp hb).1
        (by rw [he1]; abel)
  -- Linear independence of `simp` over ℤ
  exact hsimp_nonpos

private lemma simple_roots_linind {r : ℕ}
    (D : Finset ((Fin r → ℤ) × (Fin r → ℤ)))
    (h : Fin r → ℤ)
    (hD_pair : ∀ d ∈ D, pair d.1 d.2 = 2)
    (hD_refl : ∀ d ∈ D, ∀ e ∈ D,
      (e.1 - pair e.1 d.2 • d.1, e.2 - pair d.1 e.2 • d.2) ∈ D)
    (hD_uniq : ∀ d ∈ D, ∀ e ∈ D, (d.1 = e.1 ∨ d.2 = e.2) → d = e)
    (hD_neg : ∀ d ∈ D, (-d.1, -d.2) ∈ D)
    (hD_orth_zero : ∀ x : Fin r → ℤ,
      x ∈ Submodule.span ℤ ((D.image Prod.fst : Finset (Fin r → ℤ)) : Set (Fin r → ℤ)) →
      (∀ d ∈ D, pair x d.2 = 0) → x = 0)
    (hreg : ∀ d ∈ D, pair d.1 h ≠ 0)
    (pos simp : Finset ((Fin r → ℤ) × (Fin r → ℤ)))
    (hpos_def : ∀ d, d ∈ pos ↔ d ∈ D ∧ 0 < pair d.1 h)
    (hsimp_iff : ∀ d, d ∈ simp ↔ d ∈ pos ∧ ∀ a ∈ pos, ∀ b ∈ pos, d.1 ≠ a.1 + b.1) :
    ∀ c : ((Fin r → ℤ) × (Fin r → ℤ)) → ℤ,
      ∑ e ∈ simp, c e • e.1 = 0 → ∀ e ∈ simp, c e = 0 := by
  let Bform := V4LRU.RootData.Bform D
  have hB_comm : ∀ x y, Bform x y = Bform y x := Bform_comm D
  have hB_add_l : ∀ x y z, Bform (x + y) z = Bform x z + Bform y z := Bform_add_l D
  have hB_smul_l : ∀ c x y, Bform (c • x) y = c * Bform x y := Bform_smul_l D
  have hB_nn : ∀ x, 0 ≤ Bform x x := Bform_nn D
  have hB_pos_of_mem : ∀ d ∈ D, 0 < Bform d.1 d.1 := fun _ hd => Bform_pos_of_mem D hD_pair hd
  have hB_eq_pair : ∀ d ∈ D, ∀ x, 2 * Bform x d.1 = pair x d.2 * Bform d.1 d.1 :=
    fun _ hd x => Bform_eq_pair D hD_pair hD_refl hd x
  have hsimp_nonpos := simple_roots_nonpos D h hD_pair hD_refl hD_uniq hD_neg hD_orth_zero hreg pos simp hpos_def hsimp_iff
  have hsimp_linind : ∀ c : ((Fin r → ℤ) × (Fin r → ℤ)) → ℤ,
      ∑ e ∈ simp, c e • e.1 = 0 → ∀ e ∈ simp, c e = 0 := by
    intro c hc
    let Pset := simp.filter fun e => 0 < c e
    let Nset := simp.filter fun e => c e < 0
    let v : Fin r → ℤ := ∑ e ∈ Pset, c e • e.1
    have hv_eq : v = ∑ e ∈ Nset, (-c e) • e.1 := by
      have hsplit : ∑ e ∈ simp, c e • e.1 =
          (∑ e ∈ Pset, c e • e.1) + (∑ e ∈ Nset, c e • e.1) := by
        rw [← Finset.sum_union (Finset.disjoint_left.mpr fun e h1 h2 => by
          have := (Finset.mem_filter.mp h1).2
          have := (Finset.mem_filter.mp h2).2; omega)]
        symm
        apply Finset.sum_subset
        · intro e he; rcases Finset.mem_union.mp he with h1 | h2
          · exact (Finset.mem_filter.mp h1).1
          · exact (Finset.mem_filter.mp h2).1
        · intro e he hnot
          have h1 : ¬ 0 < c e := fun h => hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, h⟩))
          have h2 : ¬ c e < 0 := fun h => hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, h⟩))
          have : c e = 0 := by omega
          simp [this]
      rw [hsplit] at hc
      calc v = -∑ e ∈ Nset, c e • e.1 := eq_neg_of_add_eq_zero_left hc
        _ = ∑ e ∈ Nset, (-c e) • e.1 := by rw [← Finset.sum_neg_distrib]; simp
    have hB_vv : Bform v v ≤ 0 := by
      have hB_sum_l : ∀ (s : Finset ((Fin r → ℤ) × (Fin r → ℤ)))
          (f : ((Fin r → ℤ) × (Fin r → ℤ)) → Fin r → ℤ) y,
          Bform (∑ e ∈ s, f e) y = ∑ e ∈ s, Bform (f e) y := by
        intro s f y
        induction s using Finset.induction_on with
        | empty => simp [Bform, V4LRU.RootData.Bform, pair]
        | insert a s ha ih => rw [Finset.sum_insert ha, hB_add_l, ih, Finset.sum_insert ha]
      calc Bform v v = Bform v (∑ e ∈ Nset, (-c e) • e.1) := by conv_rhs => rw [← hv_eq]
        _ = ∑ a ∈ Pset, c a * ∑ b ∈ Nset, (-c b) * Bform a.1 b.1 := by
            rw [hB_sum_l]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [hB_smul_l, hB_comm, hB_sum_l]
            congr 1
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [hB_smul_l, hB_comm]
        _ ≤ 0 := Finset.sum_nonpos fun a ha => mul_nonpos_of_nonneg_of_nonpos
            (le_of_lt (Finset.mem_filter.mp ha).2)
            (Finset.sum_nonpos fun b hb => mul_nonpos_of_nonneg_of_nonpos
              (by have := (Finset.mem_filter.mp hb).2; omega)
              (by
                have ha' := (Finset.mem_filter.mp ha).1
                have hb' := (Finset.mem_filter.mp hb).1
                have hne : a ≠ b := fun he => by
                  have h1 := (Finset.mem_filter.mp ha).2
                  have h2 := (Finset.mem_filter.mp hb).2; rw [he] at h1; omega
                have hnp := hsimp_nonpos a ha' b hb' hne
                have hbD := ((hpos_def b).mp ((hsimp_iff b).mp hb').1).1
                have heq := hB_eq_pair b hbD a.1
                have hBb := hB_pos_of_mem b hbD
                have hmul_np : pair a.1 b.2 * Bform b.1 b.1 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hnp hBb.le
                linarith))
    have hB_vv0 : Bform v v = 0 := le_antisymm hB_vv (hB_nn v)
    -- Wait: Bform v v = 0 implies pair v d.2 = 0 for all d ∈ D; we need pair v h = 0!
    -- For v = ∑_{Pset} c e • e.1, pair v d.2 = 0 for all d ∈ D means v = 0 (since roots span X/Z)
    have hPempty : Pset = ∅ := by
      have hv_zero : v = 0 := by
        apply hD_orth_zero v
        · refine Submodule.sum_mem _ fun e he => Submodule.smul_mem _ _ ?_
          exact Submodule.subset_span (Finset.mem_coe.mpr
            (Finset.mem_image_of_mem _ ((hpos_def e).mp ((hsimp_iff e).mp (Finset.mem_filter.mp he).1).1).1))
        · intro d hd
          have hle := Finset.single_le_sum (f := fun x => pair v x.2 ^ 2) (fun x _ => sq_nonneg _) hd
          have hsq : ∑ x ∈ D, pair v x.2 ^ 2 = 0 := by simpa only [Bform, V4LRU.RootData.Bform, sq] using hB_vv0
          rw [hsq] at hle
          exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
      by_contra hne
      obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hpos_v : 0 < pair v h := by
        have hpv : pair v h = ∑ e ∈ Pset, c e * pair e.1 h := by
          unfold v pair
          simp only [Finset.sum_apply, smul_eq_mul, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun e _ => by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _
        rw [hpv]
        exact Finset.sum_pos (fun e he => mul_pos (Finset.mem_filter.mp he).2
          ((hpos_def e).mp ((hsimp_iff e).mp (Finset.mem_filter.mp he).1).1).2) ⟨e₀, he₀⟩
      rw [hv_zero] at hpos_v; simp [pair] at hpos_v
    have hNempty : Nset = ∅ := by
      by_contra hne
      obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      rw [show v = ∑ e ∈ Pset, c e • e.1 from rfl, hPempty, Finset.sum_empty] at hv_eq
      have hpos_v : 0 < pair (∑ e ∈ Nset, (-c e) • e.1) h := by
        have hpv : pair (∑ e ∈ Nset, (-c e) • e.1) h = ∑ e ∈ Nset, (-c e) * pair e.1 h := by
          unfold pair
          simp only [Finset.sum_apply, smul_eq_mul, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun e _ => by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _
        rw [hpv]
        exact Finset.sum_pos (fun e he => mul_pos
          (by have := (Finset.mem_filter.mp he).2; omega)
          ((hpos_def e).mp ((hsimp_iff e).mp (Finset.mem_filter.mp he).1).1).2) ⟨e₀, he₀⟩
      have hp0 : pair (∑ e ∈ Nset, (-c e) • e.1) h = 0 := by rw [← hv_eq]; simp [pair]
      omega
    intro e he
    by_contra hcz
    rcases lt_or_gt_of_ne hcz with hlt | hgt
    · have : e ∈ Nset := Finset.mem_filter.mpr ⟨he, hlt⟩; simp [hNempty] at this
    · have : e ∈ Pset := Finset.mem_filter.mpr ⟨he, hgt⟩; simp [hPempty] at this
  exact hsimp_linind



lemma exists_simple_root_orbit_cochars {n r : ℕ} {Γ : Type} [Group Γ] [TopologicalSpace Γ] [ContinuousMul Γ]
    (w : Fin n → Fin r → ℤ) (D : Finset ((Fin r → ℤ) × (Fin r → ℤ)))
    (σ : Γ →* Equiv.Perm (Fin n)) (α β : Γ →* ((Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)))
    (h : Fin r → ℤ)
    (hα_w : ∀ g i, α g (w i) = w (σ g i))
    (hpair_eq : ∀ g x y, pair (α g x) (β g y) = pair x y)
    (hker_open : IsOpen (σ.ker : Set Γ))
    (hker : ∀ g ∈ σ.ker, α g = 1 ∧ β g = 1)
    (hD_pres : ∀ g d, d ∈ D → (α g d.1, β g d.2) ∈ D)
    (hD_pair : ∀ d ∈ D, pair d.1 d.2 = 2)
    (hD_refl : ∀ d ∈ D, ∀ e ∈ D,
      (e.1 - pair e.1 d.2 • d.1, e.2 - pair d.1 e.2 • d.2) ∈ D)
    (hD_uniq : ∀ d ∈ D, ∀ e ∈ D, (d.1 = e.1 ∨ d.2 = e.2) → d = e)
    (hD_neg : ∀ d ∈ D, (-d.1, -d.2) ∈ D)
    (hD_orth_zero : ∀ x : Fin r → ℤ,
      x ∈ Submodule.span ℤ ((D.image Prod.fst : Finset (Fin r → ℤ)) : Set (Fin r → ℤ)) →
      (∀ d ∈ D, pair x d.2 = 0) → x = 0)
    (hfix : ∀ g i, pair (w (σ g i)) h = pair (w i) h)
    (hreg : ∀ d ∈ D, pair d.1 h ≠ 0)
    (hw_span : ∀ a : Fin r → ℤ, ∃ e : Fin n → ℤ, ∀ j, a j = ∑ i, e i * w i j)
    (hcomp : CompactSpace Γ)
    (pos simp : Finset ((Fin r → ℤ) × (Fin r → ℤ)))
    (hpos_def : ∀ d, d ∈ pos ↔ d ∈ D ∧ 0 < pair d.1 h)
    (hsimp_iff : ∀ d, d ∈ simp ↔ d ∈ pos ∧ ∀ a ∈ pos, ∀ b ∈ pos, d.1 ≠ a.1 + b.1) :
    (∀ g, β g h = h) ∧
    (∀ d ∈ pos, ∃ c : ((Fin r → ℤ) × (Fin r → ℤ)) → ℕ,
      (∀ e ∉ simp, c e = 0) ∧ d.1 = ∑ e ∈ simp, (c e : ℤ) • e.1) ∧
    (∀ d ∈ simp, ∀ g, (α g d.1, β g d.2) ∈ simp) ∧
    (∀ d₀ ∈ simp, ∃ b : Fin r → ℤ,
      (∀ g i, pair (w (σ g i)) b = pair (w i) b) ∧
      (∀ e ∈ simp, (∃ g : Γ, α g d₀.1 = e.1) → 0 < pair e.1 b) ∧
      (∀ e ∈ simp, (¬ ∃ g : Γ, α g d₀.1 = e.1) → pair e.1 b = 0) ∧
      (∀ d ∈ pos, 0 ≤ pair d.1 b)) ∧
    (∀ x : Fin r → ℤ,
      (∀ g, β g x = x) →
      (∀ d ∈ D, pair d.1 x = 0) ∨ ∃ d ∈ D, pair d.1 x ≠ 0) := by
  have hβh : ∀ g, β g h = h := by
    intro g; funext j
    have h0 : ∀ i, pair (w i) (β g h - h) = 0 := by
      intro i
      rw [pair_sub_right]
      have h1 : pair (w i) (β g h) = pair (w (σ g⁻¹ i)) h := by
        rw [← hpair_eq g⁻¹ (w i) (β g h), hα_w]
        have : β g⁻¹ (β g h) = h := by
          change (β g⁻¹ * β g) h = h; rw [← map_mul, inv_mul_cancel, map_one]; rfl
        rw [this]
      rw [h1, hfix g⁻¹ i, sub_self]
    obtain ⟨e, he⟩ := hw_span (Pi.single j 1)
    have hsing : Pi.single j 1 = ∑ i, e i • w i := by
      funext k; simp [he k, Finset.sum_apply]
    have hcalc : pair (Pi.single j 1) (β g h - h) = 0 := by
      rw [hsing]; unfold pair
      calc ∑ k, (∑ i, e i • w i) k * (β g h - h) k
          = ∑ i, e i * pair (w i) (β g h - h) := by
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ => by
              unfold pair; rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _
        _ = 0 := by simp [h0]
    have : (β g h - h) j = 0 := by simpa [pair, Pi.single_apply] using hcalc
    exact sub_eq_zero.mp this
  have hpos_pres : ∀ g d, d ∈ pos → (α g d.1, β g d.2) ∈ pos := by
    intro g d hd
    have hd' := (hpos_def d).mp hd
    refine (hpos_def _).mpr ⟨hD_pres g d hd'.1, ?_⟩
    have : pair (α g d.1) h = pair d.1 h := by
      have hp := hpair_eq g d.1 h
      rwa [hβh g] at hp
    rw [this]; exact hd'.2
  have hsimp_pres : ∀ d ∈ simp, ∀ g, (α g d.1, β g d.2) ∈ simp := by
    intro d hd g
    have hd' := (hsimp_iff d).mp hd
    refine (hsimp_iff _).mpr ⟨hpos_pres g d hd'.1, fun a ha b hb heq => ?_⟩
    have ha' := hpos_pres g⁻¹ a ha
    have hb' := hpos_pres g⁻¹ b hb
    apply hd'.2 _ ha' _ hb'
    have := congrArg (α g⁻¹) heq
    rw [map_add] at this
    have hg : α g⁻¹ (α g d.1) = d.1 := by
      change (α g⁻¹ * α g) d.1 = d.1; rw [← map_mul, inv_mul_cancel, map_one]; rfl
    rwa [hg] at this
  have hpos_span : ∀ d ∈ pos, ∃ c : ((Fin r → ℤ) × (Fin r → ℤ)) → ℕ,
      (∀ e ∉ simp, c e = 0) ∧ d.1 = ∑ e ∈ simp, (c e : ℤ) • e.1 := by
    have hgen : ∀ (m : ℕ) (d : (Fin r → ℤ) × (Fin r → ℤ)), d ∈ pos → (pair d.1 h).toNat = m →
        ∃ c : ((Fin r → ℤ) × (Fin r → ℤ)) → ℕ,
          (∀ e ∉ simp, c e = 0) ∧ d.1 = ∑ e ∈ simp, (c e : ℤ) • e.1 := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro d hd hht
        by_cases hsm : d ∈ simp
        · refine ⟨fun e => if e = d then 1 else 0, fun e he => ?_, ?_⟩
          · simp [show e ≠ d from fun h => he (h ▸ hsm)]
          · simp [hsm]
        · have hnot : ¬ ∀ a ∈ pos, ∀ b ∈ pos, d.1 ≠ a.1 + b.1 :=
            fun h' => hsm ((hsimp_iff d).mpr ⟨hd, h'⟩)
          push Not at hnot
          obtain ⟨a, ha, b, hb, hab⟩ := hnot
          have hpa : 0 < pair a.1 h := ((hpos_def a).mp ha).2
          have hpb : 0 < pair b.1 h := ((hpos_def b).mp hb).2
          have hpd : pair d.1 h = pair a.1 h + pair b.1 h := by rw [hab, pair_add_left]
          have hma : (pair a.1 h).toNat < m := by omega
          have hmb : (pair b.1 h).toNat < m := by omega
          obtain ⟨ca, hca0, hca⟩ := ih _ hma a ha rfl
          obtain ⟨cb, hcb0, hcb⟩ := ih _ hmb b hb rfl
          refine ⟨fun e => ca e + cb e, fun e he => by simp [hca0 e he, hcb0 e he], ?_⟩
          rw [hab, hca, hcb, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun e _ => by push_cast; rw [add_smul]
    exact fun d hd => hgen _ d hd rfl
  have hsimp_linind := simple_roots_linind D h hD_pair hD_refl hD_uniq hD_neg hD_orth_zero hreg pos simp hpos_def hsimp_iff
  refine ⟨hβh, hpos_span, hsimp_pres, ?_, ?_⟩
  · -- Construct fundamental Γ-fixed cocharacter b_O for the Γ-orbit of d₀
    intro d₀ hd₀
    -- First obtain a finite quotient image of α and β
    have : Finite (Γ ⧸ σ.ker) := by
      have hcov : Set.univ ⊆ ⋃ g : Γ, (fun x => g * x) '' (σ.ker : Set Γ) := by
        intro x _; exact Set.mem_iUnion.mpr ⟨x, 1, σ.ker.one_mem, mul_one x⟩
      obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
        (fun g : Γ => (fun x => g * x) '' (σ.ker : Set Γ))
        (fun g => by
          have : (fun x => g * x) '' (σ.ker : Set Γ) = (fun x => g⁻¹ * x) ⁻¹' (σ.ker : Set Γ) := by
            ext y; simp [Set.mem_image, inv_mul_eq_iff_eq_mul]
          rw [this]; exact hker_open.preimage (continuous_const.mul continuous_id))
        hcov
      refine Finite.of_surjective (fun g : s => QuotientGroup.mk g.val) fun q => ?_
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨g, hg, y, hy, hgy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
      refine ⟨⟨g, hg⟩, QuotientGroup.eq.mpr ?_⟩
      have : g⁻¹ * x = y := by rw [← hgy, inv_mul_cancel_left]
      rwa [this]
    let : Fintype (Γ ⧸ σ.ker) := Fintype.ofFinite _
    let repQ : Γ ⧸ σ.ker → Γ := fun q => (QuotientGroup.mk_surjective q).choose
    have hrepQ : ∀ q, QuotientGroup.mk (repQ q) = q :=
      fun q => (QuotientGroup.mk_surjective q).choose_spec
    -- Construct a rational linear functional f₀ : (Fin r → ℚ) →ₗ[ℚ] ℚ taking 1 on orbit(d₀) and 0 on other simple roots
    let simpQ : simp → (Fin r → ℚ) := fun e i => (e.val.1 i : ℚ)
    have hliQ : LinearIndependent ℚ simpQ := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      -- Clear denominators
      let den : ℕ := ∏ e : simp, (c e).den
      have hden_pos : 0 < den := Finset.prod_pos fun e _ => (c e).pos
      let cz : ((Fin r → ℤ) × (Fin r → ℤ)) → ℤ :=
        fun e => if he : e ∈ simp then ((den : ℚ) * c ⟨e, he⟩).num else 0
      have hcz_cast : ∀ e : simp, (cz e.val : ℚ) = (den : ℚ) * c e := by
        intro e
        have hdvd : (c e).den ∣ den := Finset.dvd_prod_of_mem _ (Finset.mem_univ e)
        obtain ⟨k, hk⟩ := hdvd
        have heq : (den : ℚ) * c e = (((k : ℤ) * (c e).num : ℤ) : ℚ) := by
          rw [hk]; push_cast
          have hrat : ((c e).den : ℚ) * c e = (c e).num := by
            have := Rat.mul_den_eq_num (c e); linarith
          calc ((c e).den : ℚ) * (k : ℚ) * c e = (k : ℚ) * (((c e).den : ℚ) * c e) := by ring
            _ = (k : ℚ) * (c e).num := by rw [hrat]
        simp only [cz, dif_pos e.property, heq, Rat.num_intCast]
      have hsumZ : ∑ e ∈ simp, cz e • e.1 = 0 := by
        funext j
        have hq : ((∑ e ∈ simp, cz e • e.1) j : ℚ) = 0 := by
          have hj := congrFun hc j
          calc ((∑ e ∈ simp, cz e • e.1) j : ℚ)
              = ∑ e : simp, (cz e.val : ℚ) * (e.val.1 j : ℚ) := by
                rw [Finset.sum_apply, Int.cast_sum, ← Finset.sum_coe_sort simp]
                exact Finset.sum_congr rfl fun e _ => by simp
            _ = (den : ℚ) * (∑ e : simp, c e * (e.val.1 j : ℚ)) := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun e _ => by rw [hcz_cast e, mul_assoc]
            _ = 0 := by simpa [simpQ, Finset.sum_apply, smul_eq_mul] using congrArg ((den : ℚ) * ·) hj
        exact_mod_cast hq
      intro e
      have h0 := hsimp_linind cz hsumZ e.val e.property
      have hq0 := hcz_cast e
      rw [h0, Int.cast_zero] at hq0
      have hden_ne : (den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hden_pos.ne'
      exact (mul_eq_zero.mp hq0.symm).resolve_left hden_ne
    -- Extend linear functional from span(simpQ) to all of Fin r → ℚ
    let tgt : simp → ℚ := fun e => if ∃ g : Γ, α g d₀.1 = e.val.1 then 1 else 0
    let Ssub := Submodule.span ℚ (Set.range simpQ)
    let fS : Ssub →ₗ[ℚ] ℚ :=
      (Finsupp.linearCombination ℚ tgt).comp (hliQ.repr.comp
        (LinearEquiv.ofEq _ _ rfl).toLinearMap)
    obtain ⟨fQ, hfQ⟩ := fS.exists_extend
    let bQ : Fin r → ℚ := fun j => fQ (Pi.single j 1)
    have hbQ_eval : ∀ e : simp, ∑ j : Fin r, (e.val.1 j : ℚ) * bQ j = tgt e := by
      intro e
      have h1 : ∑ j : Fin r, (e.val.1 j : ℚ) * bQ j = fQ (simpQ e) := by
        have : simpQ e = ∑ j : Fin r, (e.val.1 j : ℚ) • Pi.single j 1 := by
          funext k; simp [simpQ, Finset.sum_apply, Pi.single_apply]
        conv_rhs => rw [this, map_sum]
        exact Finset.sum_congr rfl fun j _ => by simp [bQ, map_smul]
      rw [h1]
      have hmem : simpQ e ∈ Ssub := Submodule.subset_span ⟨e, rfl⟩
      have h2 := LinearMap.congr_fun hfQ ⟨simpQ e, hmem⟩
      have hrep : hliQ.repr ⟨simpQ e, hmem⟩ = Finsupp.single e 1 := by
        apply hliQ
        rw [hliQ.linearCombination_repr, Finsupp.linearCombination_single, one_smul]
      have h3 : fQ (simpQ e) = fS ⟨simpQ e, hmem⟩ := h2
      rw [h3]
      change (Finsupp.linearCombination ℚ tgt) (hliQ.repr ⟨simpQ e, hmem⟩) = tgt e
      rw [hrep, Finsupp.linearCombination_single, one_smul]
    -- Clear denominators of bQ to obtain b₀ ∈ X
    let m₀ : ℕ := ∏ j : Fin r, (bQ j).den
    have hm₀_pos : 0 < m₀ := Finset.prod_pos fun j _ => (bQ j).pos
    let b₀ : Fin r → ℤ := fun j => ((m₀ : ℚ) * bQ j).num
    have hb₀_cast : ∀ j : Fin r, (b₀ j : ℚ) = (m₀ : ℚ) * bQ j := by
      intro j
      obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun j : Fin r => (bQ j).den) (Finset.mem_univ j)
      have heq : (m₀ : ℚ) * bQ j = (((k : ℤ) * (bQ j).num : ℤ) : ℚ) := by
        have hm0 : (m₀ : ℚ) = ((bQ j).den : ℚ) * (k : ℚ) := by exact_mod_cast hk
        rw [hm0]; push_cast
        have hrat : ((bQ j).den : ℚ) * bQ j = (bQ j).num := by
          have := Rat.mul_den_eq_num (bQ j); linarith
        calc ((bQ j).den : ℚ) * (k : ℚ) * bQ j = (k : ℚ) * (((bQ j).den : ℚ) * bQ j) := by ring
          _ = (k : ℚ) * (bQ j).num := by rw [hrat]
      simp only [b₀, heq, Rat.num_intCast]
    have hb₀_eval : ∀ e : simp, pair e.val.1 b₀ =
        if ∃ g : Γ, α g d₀.1 = e.val.1 then (m₀ : ℤ) else 0 := by
      intro e
      have hq : (pair e.val.1 b₀ : ℚ) =
          (if ∃ g : Γ, α g d₀.1 = e.val.1 then (m₀ : ℤ) else 0 : ℚ) := by
        calc (pair e.val.1 b₀ : ℚ)
            = ∑ j, (e.val.1 j : ℚ) * (b₀ j : ℚ) := by simp [pair]
          _ = (m₀ : ℚ) * ∑ j, (e.val.1 j : ℚ) * bQ j := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => by rw [hb₀_cast j]; ring
          _ = (m₀ : ℚ) * tgt e := by rw [hbQ_eval e]
          _ = (if ∃ g : Γ, α g d₀.1 = e.val.1 then (m₀ : ℤ) else 0 : ℚ) := by
              by_cases h : ∃ g : Γ, α g d₀.1 = e.val.1 <;> simp [tgt, h]
      exact_mod_cast hq
    -- Average b₀ over the finite quotient Γ ⧸ σ.ker
    let b : Fin r → ℤ := ∑ q : Γ ⧸ σ.ker, β (repQ q) b₀
    have hβb : ∀ g : Γ, β g b = b := by
      intro g
      rw [map_sum]
      refine Finset.sum_bij (fun q _ => QuotientGroup.mk g * q) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => mul_left_cancel h)
        (fun q _ => ⟨(QuotientGroup.mk g)⁻¹ * q, Finset.mem_univ _, mul_inv_cancel_left _ _⟩)
        (fun q _ => ?_)
      have hmem : (repQ (QuotientGroup.mk g * q))⁻¹ * (g * repQ q) ∈ σ.ker := by
        rw [← QuotientGroup.eq]
        simp [hrepQ]
      have h1 : β ((repQ (QuotientGroup.mk g * q))⁻¹ * (g * repQ q)) = 1 := (hker _ hmem).2
      have h2 : β (g * repQ q) = β (repQ (QuotientGroup.mk g * q)) := by
        calc β (g * repQ q) = β (repQ (QuotientGroup.mk g * q) *
              ((repQ (QuotientGroup.mk g * q))⁻¹ * (g * repQ q))) := by group
          _ = β (repQ (QuotientGroup.mk g * q)) * 1 := by rw [map_mul, h1]
          _ = β (repQ (QuotientGroup.mk g * q)) := mul_one _
      rw [← mul_apply_eq_comp, ← map_mul, h2]
    have hfix_b : ∀ g i, pair (w (σ g i)) b = pair (w i) b := by
      intro g i
      have := hpair_eq g (w i) b
      rw [hα_w, hβb] at this; exact this
    have hpair_b_sum : ∀ e : simp, pair e.val.1 b =
        if ∃ g : Γ, α g d₀.1 = e.val.1 then (Fintype.card (Γ ⧸ σ.ker) : ℤ) * m₀ else 0 := by
      intro e
      have hsum : pair e.val.1 b =
          ∑ q : Γ ⧸ σ.ker, pair (α (repQ q)⁻¹ e.val.1) b₀ := by
        unfold b pair
        simp only [Finset.sum_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        have := hpair_eq (repQ q)⁻¹ e.val.1 (β (repQ q) b₀)
        have h1 : β (repQ q)⁻¹ (β (repQ q) b₀) = b₀ := by
          change (β (repQ q)⁻¹ * β (repQ q)) b₀ = b₀
          rw [← map_mul, inv_mul_cancel, map_one]; rfl
        rw [h1] at this; exact this.symm
      rw [hsum]
      have hterm : ∀ q : Γ ⧸ σ.ker, pair (α (repQ q)⁻¹ e.val.1) b₀ =
          if ∃ g : Γ, α g d₀.1 = e.val.1 then (m₀ : ℤ) else 0 := by
        intro q
        let e' : simp := ⟨(α (repQ q)⁻¹ e.val.1, β (repQ q)⁻¹ e.val.2),
          hsimp_pres e.val e.property (repQ q)⁻¹⟩
        have heq := hb₀_eval e'
        have horb : (∃ g : Γ, α g d₀.1 = e'.val.1) ↔ (∃ g : Γ, α g d₀.1 = e.val.1) := by
          constructor
          · rintro ⟨g, hg⟩
            refine ⟨repQ q * g, ?_⟩
            have := congrArg (α (repQ q)) hg
            simpa only [map_mul, Equiv.Perm.mul_apply, mul_apply_eq_comp, e',
              show α (repQ q) (α (repQ q)⁻¹ e.val.1) = e.val.1 by
                change (α (repQ q) * α (repQ q)⁻¹) e.val.1 = e.val.1
                rw [← map_mul, mul_inv_cancel, map_one]; rfl] using this
          · rintro ⟨g, hg⟩
            refine ⟨(repQ q)⁻¹ * g, ?_⟩
            rw [map_mul, mul_apply_eq_comp, hg]
        simpa only [e', horb] using heq
      simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      by_cases h : ∃ g : Γ, α g d₀.1 = e.val.1 <;> simp [h]
    refine ⟨b, hfix_b, ?_, ?_, ?_⟩
    · intro e he horb
      rw [hpair_b_sum ⟨e, he⟩, if_pos horb]
      exact mul_pos (Int.natCast_pos.mpr Fintype.card_pos) (Int.natCast_pos.mpr hm₀_pos)
    · intro e he hnorb
      rw [hpair_b_sum ⟨e, he⟩, if_neg hnorb]
    · intro d hd
      obtain ⟨c, _, hc⟩ := hpos_span d hd
      rw [hc]
      have hlin : pair (∑ e ∈ simp, (c e : ℤ) • e.1) b =
          ∑ e ∈ simp, (c e : ℤ) * pair e.1 b := by
        unfold pair
        simp only [Finset.sum_apply, smul_eq_mul, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun e _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _
      rw [hlin]
      refine Finset.sum_nonneg fun e he => mul_nonneg (Int.natCast_nonneg _) ?_
      rw [hpair_b_sum ⟨e, he⟩]
      by_cases h : ∃ g : Γ, α g d₀.1 = e.1
      · simp only [h, ite_true]
        exact mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      · simp [h]
  · intro x _
    by_cases h : ∀ d ∈ D, pair d.1 x = 0
    · exact Or.inl h
    · push Not at h; exact Or.inr h

end
end V4LRU.RootData
